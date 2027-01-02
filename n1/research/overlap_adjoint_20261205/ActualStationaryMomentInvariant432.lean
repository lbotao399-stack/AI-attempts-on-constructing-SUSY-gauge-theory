import ActualStationaryGraphHav432
import ActualRegisteredPositiveFaceCore432

/-! Fresh stationary ordinary curvature moment for the
complete actual old scalar incidence. The historical module
of this name is absent. The exact reconstruction follows
T12-actual-complete-measured-scalar-moment-H-translation-color-reindex-dec31.md:
trace over six positive planes and three physical colors,
normalized by 18 times actual spatial root cardinality.
No finite selected keep, fictitious constant periodic
potential, spin H factor, or new fitted coefficient.
The original lower stationary graph/axis/curvature types
remain prerequisites. Source candidate, not historical byte
identity or strict native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {N:ℕ+}

/-- The true oriented positive plane index in the old
single-grid gauge symbol. -/
def actualStationaryPlaneHistFace(p:ActualStationaryPlane):HistTwo :=
  actualOldPositivePairHistTwo432 p.val.1 p.val.2 p.property

theorem actualStationaryPlaneHistFace_injective:
    Function.Injective actualStationaryPlaneHistFace := by
  intro p q h
  have hp:=actualOldPositivePairHistTwoAxes432 p.val.1 p.val.2 p.property
  have hq:=actualOldPositivePairHistTwoAxes432 q.val.1 q.val.2 q.property
  have h0:=congrArg (fun I:HistTwo=>orderedFaceAxis I 0) h
  have h1:=congrArg (fun I:HistTwo=>orderedFaceAxis I 1) h
  change orderedFaceAxis (actualOldPositivePairHistTwo432 p.val.1 p.val.2 p.property) 0=
    orderedFaceAxis (actualOldPositivePairHistTwo432 q.val.1 q.val.2 q.property) 0 at h0
  change orderedFaceAxis (actualOldPositivePairHistTwo432 p.val.1 p.val.2 p.property) 1=
    orderedFaceAxis (actualOldPositivePairHistTwo432 q.val.1 q.val.2 q.property) 1 at h1
  rw [hp.1,hq.1] at h0
  rw [hp.2,hq.2] at h1
  apply Subtype.ext
  exact Prod.ext h0 h1

/-- Positive sorted image of the actual physical plane.
Orientation sign is separately carried by the original
signed face coefficient, not this plane index. -/
def actualStationaryPlaneMap(σ:Equiv.Perm (Fin 4))
    (p:ActualStationaryPlane):ActualStationaryPlane := by
  by_cases h:σ p.val.1<σ p.val.2
  · exact ⟨(σ p.val.1,σ p.val.2),h⟩
  · have hn:σ p.val.2≠σ p.val.1:=fun hh=>ne_of_lt p.property
      (σ.injective hh.symm)
    exact ⟨(σ p.val.2,σ p.val.1),lt_of_le_of_ne (le_of_not_gt h) hn⟩

/-- One original formal ordinary constant-curvature read.
An actual based path does not contribute transport at the
flat degree-one curvature germ. Winding is deliberately zero
in this ordinary moment only; its physical coefficient is
not removed from R or I. Sign is the literal stored based
orientation, including the inverse orientation case. -/
def actualStationaryOrdinaryFace
    (p:ActualStationaryBasedCurvature)(v:ActualStationaryPlane):ℂ :=
  match p with
  | ⟨_,.face i j,s⟩ =>
      if i=v.val.1 ∧ j=v.val.2 then (s:ℂ)
      else if i=v.val.2 ∧ j=v.val.1 then -(s:ℂ) else 0
  | _ => 0

/-- Genuine adjoint SU(2) normalized Haar/reality coefficient
projection: one shared color pair, not independent averaging
of its two slots. Same exact formula as the explicit new
physical scalar candidate, but on the original lower tensor
type and all original incidence keys. -/
def actualStationaryScalarColorReality
    (B:ActualStationaryScalarTensor N):ActualStationaryScalarTensor N :=
  fun u args cs =>
    if cs 0=cs 1 then (((∑ c:Fin 3,B u args (fun _=>c)).re/3):ℂ)
    else 0

/-- Complete ordered pair moment of one original scalar
occurrence. No derivative path is resummed into a different
curvature coefficient. The actual raw Hessian has its
original factor 1/2 already. -/
def actualStationaryScalarPairMoment
    (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N)
    (u:Paper.Lattice N)(p:ActualStationaryScalarKey inc u)
    (planes:Fin 2→ActualStationaryPlane)(colors:Fin 2→Fin 3):ℂ :=
  B u p.1 colors *
    ∏ q:Fin 2,actualStationaryOrdinaryFace
      (actualStationaryScalarHit inc u p q) (planes q)

def actualStationaryScalarMomentEntry
    (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N)
    (u:Paper.Lattice N)(planes:Fin 2→ActualStationaryPlane)
    (colors:Fin 2→Fin 3):ℂ :=
  ∑ p:ActualStationaryScalarKey inc u,
    actualStationaryScalarPairMoment inc B u p planes colors

/-- Full normalized common diagonal after the genuine H and
color average. The sign-character average kills distinct
planes, the permutation average is transitive on six
planes, the shared Haar pair is trace/3, and translation
is a bijection of all physical roots. This finite reduced
read equals the complete ordinary averaged moment with
those original symmetry and incidence receipts. -/
def actualStationaryMeasuredMomentTrace
    (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N):ℝ :=
  (∑ u:Paper.Lattice N,∑ p:ActualStationaryPlane,∑ c:Fin 3,
    (actualStationaryScalarMomentEntry inc B u
      (fun _=>p) (fun _=>c)).re) /
    (18*(Fintype.card (Paper.Lattice N):ℝ))

/-- Original unit gauge J has moment 1/2: subtract 2m J.
It is the complete original raw measured coefficient
read, not an independently chosen kinetic normalization. -/
def actualStationaryMeasuredUf
    (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N):ℝ :=
  2*actualStationaryMeasuredMomentTrace inc B

theorem actualFreshStationaryBareMomentZero432
    (inc:ActualStationaryAxisIncidence N):
    actualStationaryMeasuredUf inc (fun _ _ _=>0)=0 := by
  simp [actualStationaryMeasuredUf,actualStationaryMeasuredMomentTrace,
    actualStationaryScalarMomentEntry,actualStationaryScalarPairMoment]

end
end Step17Source.Occupied.Marked
