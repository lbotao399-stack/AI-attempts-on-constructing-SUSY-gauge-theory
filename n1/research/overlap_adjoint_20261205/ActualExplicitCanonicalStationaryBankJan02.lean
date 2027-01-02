import ActualOldStationaryMeasuredDegreePhysicalPrice432
import ActualOccupiedSharpOpenPathBank432
import ActualOldHistorySymmetricPhysicalBand432

/-! Explicit candidate canonical completion of the actual periodic
raw physical stationary Taylor coefficient. Uses original physical
transport and read decoders; finite occurrence labels are generated
from a rooted ordinary link walk, not supplied by a free decoder.
The old imported canonical completion need not be identical away
from leading degree. Use only in a same-law, re-fitted chronology.
Source only pending native strict replay. -/
noncomputable section
namespace Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix

variable {N : ℕ+} {Read : Type}

def reversedStep : Step → Step
  | Sum.inl a => Sum.inr a
  | Sum.inr a => Sum.inl a

def stepAxis : Step → Fin 4
  | Sum.inl a => a
  | Sum.inr a => a

def reversePath (w : List Step) : List Step := w.reverse.map reversedStep

/-- Fixed shortest lifted coordinate route, with a negative tie. -/
def actualCandidateShortestLift (u v : Paper.Lattice N) : LiftVector :=
  fun a =>
    let n : ℤ := N.val
    let r := ((v a).val : ℤ) - ((u a).val : ℤ)
    let t := r % n
    if 2*t < n then t else t-n

def actualCandidateShortestRoute (u v : Paper.Lattice N) : List Step :=
  canonicalRoute (actualCandidateShortestLift u v)

structure Inversion where
  prefix : List Step
  a : Step
  b : Step
  suffix : List Step

def firstInversion : List Step → Option Inversion
  | [] => none
  | [_] => none
  | a::b::tail =>
    if stepAxis b < stepAxis a then some ⟨[],a,b,tail⟩
    else (firstInversion (b::tail)).map (fun p => {p with prefix := a::p.prefix})

/-- Each actual swap contributes one oriented rooted square. -/
def swapLoop (p : Inversion) : List Step :=
  p.prefix ++ [p.a,p.b,reversedStep p.a,reversedStep p.b] ++ reversePath p.prefix

def swapped (p : Inversion) : List Step :=
  p.prefix ++ [p.b,p.a] ++ p.suffix

/-- Bounded fuel at least number of inversion pairs. Output retains
the actual order of all swap occurrences. -/
def bubbleLoops : ℕ → List Step → List (List Step) × List Step
  | 0,w => ([],w)
  | fuel+1,w =>
    match firstInversion w with
    | none => ([],w)
    | some p =>
      let rest := bubbleLoops fuel (swapped p)
      (swapLoop p :: rest.1, rest.2)

def actualBasedLinkLoop (u : Paper.Lattice N) (e : ActualStationaryLink N) : List Step :=
  let w : List Step := [Sum.inl e.2]
  let v := actualOccupiedPaperRouteEnd e.1 w
  actualCandidateShortestRoute u e.1 ++ w ++ reversePath (actualCandidateShortestRoute u v)

def actualWindingOccurrences (w : List Step) : List (List Step) :=
  (List.ofFn (fun a : Fin 4 =>
    let net := signedNet w a
    List.replicate (net.natAbs / N.val)
      (axisRoute a (if net<0 then -(N.val:ℤ) else (N.val:ℤ))))).flatten

def actualAxialOccurrences (u : Paper.Lattice N) (e : ActualStationaryLink N) :
    List (List Step) :=
  let w := actualBasedLinkLoop u e
  let p := bubbleLoops (w.length*w.length) w
  p.1 ++ actualWindingOccurrences (N:=N) p.2

abbrev ExplicitMarkKey (k : ℕ) (u : Paper.Lattice N) :=
  Σ args : Fin k → ActualStationaryLink N,
    (q : Fin k) → Fin (actualAxialOccurrences u (args q)).length

def actualMarkedLoop {k : ℕ} {u : Paper.Lattice N}
    (p : ExplicitMarkKey k u) (q : Fin k) : List Step :=
  (actualAxialOccurrences u (p.1 q)).get (p.2 q)

/-- Raw physical measured degree coefficient, in the already signed
finite physical frame. Do not multiply a second AP seam sign. Full
signed symmetry before measurement and exact physical derivative
binding are required from the original source. -/
abbrev PhysicalRawDegreeRow (N : ℕ+) (k : ℕ) :=
  SpinSite N → SpinSite N → (Fin k → ActualStationaryLink N) →
    (Fin k → Fin 3) → Fin 3 → Fin 3 → ℂ

variable (k : ℕ) (B : PhysicalRawDegreeRow N k)
variable (U : Paper.GaugeField N) (r : ActualStationaryLink N → List Read)
variable (referenceCut currentCut : Paper.Lattice N)
variable (stride : ℕ) (a : ℝ)

/-- Explicit new canonical numerical completion. Gauge curvature loops
are periodic: unlike matter endpoint AP translations, no seam sign
is inserted into a based gauge-loop holonomy. Actual oriented loops
encode the incidence signs once. -/
def actualExplicitCanonicalDegreeBank :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path i _ := ExplicitMarkKey k i.1
  coeff i j p :=
    let route := actualCandidateShortestRoute i.1 j.1
    (actualOccupiedPaperAP currentCut i.1 route *
      actualOccupiedPaperAP referenceCut i.1 route) •
    ((∑ colors : Fin k → Fin 3,
       (∏ q : Fin k, (actualStationaryPaperCurvature
          (actualOccupiedPaperTransport U i.1 (actualMarkedLoop p q)) (colors q) : ℂ)) •
        (fun c e => B i j p.1 colors c e : ActualColorBlock)) *
      Paper.adjoint (actualOccupiedPaperTransport U i.1 route))
  lift i j _ := fun q => (stride:ℤ)*actualCandidateShortestLift i.1 j.1 q
  reads i j p :=
    ((actualOccupiedPaperReadList i.1 (actualCandidateShortestRoute i.1 j.1)) ++
      (List.ofFn (fun q : Fin k => actualOccupiedPaperReadList i.1 (actualMarkedLoop p q))).flatten).flatMap r
  weight i j p :=
    Real.exp (a*stride*((actualCandidateShortestRoute i.1 j.1).length+
      ∑ q : Fin k,(actualMarkedLoop p q).length))
  weight_nonneg _ _ _ := (Real.exp_pos _).le

/-- Direct physical graph symmetry: evaluate each actual pulled gauge
field in its actual pulled cut. The raw coefficient is stored in the
reference cut; the path AP ratio changes that chart once. No additional
periodic restoreAP operation is used. Native graph channel push supplies
the actual spin reality and improper negative adjoint, not the sign
bank's parity rule. The frozen raw coefficient first receives the
normalized color covariance projection, separately from this average. -/
def actualExplicitPhysicalGraphAverage
    (C : PhysicalRawDegreeRow N k) :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let A:=fun (t:Paper.Lattice N)(h:ActualStationaryHChannel) =>
    actualStationaryGraphChannelPush h t
      (actualExplicitCanonicalDegreeBank k C (actualStationaryHPullField h t U)
        (r ∘ actualStationaryHPositiveRead h t) referenceCut
        (actualOldSignedPhysicalPulledCut432 h t currentCut) stride a)
  { Path i j:=Σ t:Paper.Lattice N,Σ h:ActualStationaryHChannel,(A t h).Path i j
    coeff i j p:=(1/((Fintype.card (Paper.Lattice N):ℂ)*
      (Fintype.card ActualStationaryHChannel:ℂ))) • (A p.1 p.2.1).coeff i j p.2.2
    lift i j p:=(A p.1 p.2.1).lift i j p.2.2
    reads i j p:=(A p.1 p.2.1).reads i j p.2.2
    weight i j p:=(A p.1 p.2.1).weight i j p.2.2
    weight_nonneg i j p:=(A p.1 p.2.1).weight_nonneg i j p.2.2 }

end Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
end
