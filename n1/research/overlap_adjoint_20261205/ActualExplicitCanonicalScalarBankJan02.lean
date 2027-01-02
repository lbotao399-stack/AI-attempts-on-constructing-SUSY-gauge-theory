import ActualExplicitCanonicalStationaryBankJan02
import ActualOldStationaryScalarPairPhysicalRead432
import B7ActualOldOrdinaryStationaryMeasuredFromPhysical432

/-! Explicit direct periodic scalar completion from the actual raw
physical stationary Hessian. Matching finite graph candidate: all
oriented axial hit occurrences and their true based routes retained.
The original OLD cumulative unit Fourier metric is not replaced.
Source only, native strict replay and actual selected fit pending. -/
noncomputable section
namespace Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix

variable {N : ℕ+} {Read : Type}

def stepSign : Step → ℤ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

structure ScalarCurvatureOccurrence where
  route : List Step
  plane : Option (Fin 4 × Fin 4)
  sign : ℤ

/-- A swap records original a,b followed by −a,−b. Since a.axis>b.axis,
its canonical positive (b.axis,a.axis) orientation has sign
−sign(a) sign(b). The route itself is already oriented. -/
def swapScalarRecord (p : Inversion) : ScalarCurvatureOccurrence :=
  ⟨swapLoop p, some (stepAxis p.b,stepAxis p.a),-(stepSign p.a * stepSign p.b)⟩

def bubbleScalarRecords : ℕ → List Step → List ScalarCurvatureOccurrence × List Step
  | 0,w => ([],w)
  | fuel+1,w =>
    match firstInversion w with
    | none => ([],w)
    | some p =>
      let rest := bubbleScalarRecords fuel (swapped p)
      (swapScalarRecord p :: rest.1, rest.2)

/-- Same actual ordered based route list as the graph candidate, with
separate oriented short plane read and winding classification. -/
def scalarOccurrences (u : Paper.Lattice N) (e : ActualStationaryLink N) :
    List ScalarCurvatureOccurrence :=
  let w := actualBasedLinkLoop u e
  let p := bubbleScalarRecords (w.length*w.length) w
  p.1 ++ (actualWindingOccurrences (N:=N) p.2).map (fun q=>⟨q,none,0⟩)

abbrev ScalarOccurrenceKey (u : Paper.Lattice N) :=
  Σ args : Fin 2 → ActualStationaryLink N,
    (q : Fin 2) → Fin (scalarOccurrences u (args q)).length

def scalarOccurrence {u : Paper.Lattice N}
    (p : ScalarOccurrenceKey u) (q : Fin 2) : ScalarCurvatureOccurrence :=
  (scalarOccurrences u (p.1 q)).get (p.2 q)

variable (B : ActualStationaryScalarTensor N)
variable (U : Paper.GaugeField N) (r : ActualStationaryLink N → List Read)

/-- Exact normalized SU2 adjoint Haar scalar projection and real
reality symmetrization. Orthogonality with irreducibility of the
three-dimensional adjoint gives trace/3 δ; this is the physical
rooted invariant real Hessian. No imported historical scalar
color/reality decoder is needed for this new candidate. -/
def explicitScalarColorReality (B:ActualStationaryScalarTensor N) :
    ActualStationaryScalarTensor N :=
  fun o es cs =>
    if cs 0=cs 1 then
      (((∑ b:Fin 3,B o es (fun _=>b)).re/3):ℂ)
    else 0

/-- Raw Hessian coefficient has the explicit normalized color/reality
projection. Oriented loop route includes its sign already: no
additional sign multiplier in the physical scalar value. -/
def scalarPairValue (u : Paper.Lattice N) (p : ScalarOccurrenceKey u) : ℂ :=
  ∑ cs : Fin 2 → Fin 3,
    (explicitScalarColorReality B) u p.1 cs *
      (∏ q : Fin 2, (actualStationaryPaperCurvature
        (actualOccupiedPaperTransport U u (scalarOccurrence p q).route) (cs q) : ℂ))

def scalarPairReads (u : Paper.Lattice N) (p : ScalarOccurrenceKey u) : List Read :=
  ((List.ofFn (fun q : Fin 2=>actualOccupiedPaperReadList u (scalarOccurrence p q).route)).flatten).flatMap r

/-- Normalized actual H/translation scalar root (no AP matter sign
for a closed gauge scalar holonomy). Every selected key retains the
physical pulled read map, not a summed numerical callback. -/
abbrev AveragedScalarKey (x : Paper.Lattice N) :=
  Σ t : Paper.Lattice N,Σ h : ActualStationaryHChannel,
    ScalarOccurrenceKey (actualStationaryHSpatialInv h t x)

def averagedScalarPairValue (x : Paper.Lattice N) (p : AveragedScalarKey x) : ℂ :=
  let u := actualStationaryHSpatialInv p.2.1 p.1 x
  scalarPairValue B (actualStationaryHPullField p.2.1 p.1 U) u p.2.2 /
    ((Fintype.card (Paper.Lattice N):ℂ)*(Fintype.card ActualStationaryHChannel:ℂ))

def averagedScalarPairReads (x : Paper.Lattice N) (p : AveragedScalarKey x) : List Read :=
  scalarPairReads (r ∘ actualStationaryHPositiveRead p.2.1 p.1)
    (actualStationaryHSpatialInv p.2.1 p.1 x) p.2.2

def averagedScalarRootValue (x : Paper.Lattice N) : ℂ :=
  ∑ p : AveragedScalarKey x, averagedScalarPairValue B U x p

/-- Formal constant target plane 0,1, with fixed physical color 0.
Winding terms are explicitly excluded from the ordinary moment.
This is a coefficient read, not a periodic gauge field with constant curl. -/
def momentOccurrenceValue (h : ActualStationaryHChannel)
    (p : ScalarCurvatureOccurrence) : ℂ :=
  match p.plane with
  | none => 0
  | some (a,b) =>
    let s : ℤ := (if h.2 a then 1 else -1)*(if h.2 b then 1 else -1)*p.sign
    if h.1 a=0 ∧ h.1 b=1 then (s:ℂ)
    else if h.1 a=1 ∧ h.1 b=0 then -(s:ℂ) else 0

def averagedScalarMomentAt (x : Paper.Lattice N) : ℂ :=
  ∑ p : AveragedScalarKey x,
    let u := actualStationaryHSpatialInv p.2.1 p.1 x
    (explicitScalarColorReality B) u p.2.2.1 (fun _=>0) *
      (∏ q : Fin 2,momentOccurrenceValue p.2.1 (scalarOccurrence p.2.2 q)) /
      ((Fintype.card (Paper.Lattice N):ℂ)*(Fintype.card ActualStationaryHChannel:ℂ))

/-- Original OLD unit J full diagonal ordinary color moment =1/2.
Extract uf exactly once from complete new actual scalar R row. -/
def candidateUf : ℝ := 2*(averagedScalarMomentAt B (0:Paper.Lattice N)).re

/-- Reuse actual old unit metric history pair source and true H-average.
No numerical new kinetic unit. No AP restoration on gauge curvature. -/
def actualOldUnitRoot (gaugeHs : List ActualOrdinaryHistoryStep) (σ : ℝ)
    (x : Paper.Lattice N) : ℂ :=
  (∑ t : Paper.Lattice N,∑ h : ActualStationaryHChannel,
    let u := actualStationaryHSpatialInv h t x
    let V := actualStationaryHPullField h t U
    ∑' p : ActualStationaryFirstUnitKey,
      actualOldStationaryHistoryUnitPairValue432 gaugeHs σ V u p) /
      ((Fintype.card (Paper.Lattice N):ℂ)*(Fintype.card ActualStationaryHChannel:ℂ))

def explicitScalarIRoot (gaugeHs : List ActualOrdinaryHistoryStep) (σ : ℝ)
    (x : Paper.Lattice N) : ℂ :=
  averagedScalarRootValue B U x -
    (candidateUf B:ℂ)*actualOldUnitRoot U gaugeHs σ x

end Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
end
