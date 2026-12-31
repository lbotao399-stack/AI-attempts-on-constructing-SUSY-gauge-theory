# Concrete first-held correction and exact remaining variable-history native leaf

Current source in d01-target-native: ActualFirstSelectedHeldWickSource432.lean, ActualOccupiedPhysicalWickPrimitiveBank432.lean, ActualOccupiedSharpOpenPathBank432.lean, ActualFirstHeldGraphLogFamilies432.lean. Read-only workspace, no replay. Critical: current first held repaired computes Vs from physical fine U*, then Vfref from Vs and Vfraw from rawMID and calls first sharp primitive with both distinct. Current physical primitive bank P and Pc are from Vfref, not incoming Vs. This is precisely the OLD mixed compression and distinct-P error; previous narrow accept pre-correction was only literal old convention, NOT valid analytic native source. Do not archive/use these definitions as corrected. Need both corrections below.

## 1. Explicit same-X first source patch (fixed ratio four-box only)

In ActualFirstHeldPhysicalCoordinates.repaired, leave actual UfineStar→Vs, Us and Vraw unchanged. Delete Vfref definition; define X=repairedFine L Us Vraw (actualAuxiliaryUndoFrame Vraw forest) d0 χ. Return ⟨Vs,Us,X,X⟩. All physical raw mark evaluation stays A.rawFine z and actual fine reads. Do not change existing old definition without identifying all clients; new named variant safer. Existing graph and contour choose p.Vf and p.Vcolumn, now both X and readF=readColumn for those arguments, complete actual raw+coarse repair dependencies retained.

Minimal actual primitive helper using existing source names:
~~~lean
def actualFirstSharpSameXDistinctP1
    {N M : ℕ+} {Read : Type}
    (L : ℕ) (hL : 0<L) (Vs X : Paper.GaugeField N)
    (Ustar : Paper.GaugeField M)
    (cutF : Paper.Lattice N) (cutC : Paper.Lattice M)
    (η K a : ℝ)
    (readVs readX : (Paper.Lattice N × Fin 4) → List Read)
    (readC : (Paper.Lattice M × Fin 4) → List Read)
    (z : ℂ) : ActualPhysicalWickPrimitiveBank N M Read :=
  let raw := actualFirstSharpPhysicalWickPrimitives L hL X X Ustar
      cutF cutC η K a readX readX readC z
  let P1 := actualFirstColorP Vs cutF a readVs
  {raw with P := P1,
            Pc := ActualCountableColorPath.one.add (P1.scale (-1))}
~~~
This explicitly uses same X in M0/Mc, compression KT, physical E_p/E_h, full color grouped sharp end comparison, graph and scalar. P/Pc on incoming argument bank replaced by actual Vstar grouped bare projection, which has bounded extension at omitted-test arguments (same original cap guard). Pplus/Pminus/J unchanged spin constants. But the existing downstream actualCompressedWickValues must interpret P/Pc as INCOMING only, with P0 for compression already on raw bank, and raw comparison list independent; use Cold2 actual distinct-P0/P1 complete source. Do not feed this P into a second compression. For raw starts P1 incoming irrelevant when no old letters, but actual Regions comparison still required. The helper alone does NOT generate Regions comparison/hybrid paths or finite source coefficient; those actual signed Q path roster and full live tests still required. Graph family first uses X X and readX twice, contour same. Sharp flat subtraction groups full color products before abs, no color-path partial cancellation.

## 2. Direct actual variable-m column, not previous fixed four boxes

For increasing actual stage m=J_s−1, not 4, replace actualSmoothOffsetChoice with Fin m→Fin 4→Fin L, exact independent uniform per occurrence. Physical scalar L^{3/2}/(24 L^{4m}), total integer offset sum of m coordinates minus m(L−1)/2. Named direct literal source:
~~~lean
abbrev ActualMBoxPathChoice (m L : ℕ) :=
  (Fin m → Fin 4 → Fin L) × Equiv.Perm (Fin 4)

def actualMBoxOffset (m L : ℕ) (p : ActualMBoxPathChoice m L) :
    LiftVector :=
  fun i => (∑ j : Fin m, ((p.1 j i).val : ℤ)) -
      (m : ℤ) * (((L-1)/2 : ℕ) : ℤ)

def actualMBoxRoute (m L : ℕ) (p : ActualMBoxPathChoice m L) : List Step :=
  actualOccupiedOrderedRoute (actualMBoxOffset m L p) p.2

def actualMBoxScalar (m L : ℕ) : ℂ :=
  ((L:ℝ)*Real.sqrt L:ℝ) / ((L:ℂ)^(4*m)*24)

def actualMBoxColorColumnBank
    {N M : ℕ+} {Read : Type}
    (m L : ℕ) (X : Paper.GaugeField N) (cut : Paper.Lattice N)
    (readMap : (Paper.Lattice N × Fin 4) → List Read)
    (stride : ℕ) (a : ℝ) :
    ActualCountableColorPath (SpinSite N) (SpinSite M) Read where
  Path _ _ := ActualMBoxPathChoice m L
  coeff x y p :=
    let route := actualMBoxRoute m L p
    if actualOccupiedPaperRouteEnd x.1 route = actualSmoothRoot L y.1 ∧ x.2=y.2 then
      (actualMBoxScalar m L * actualOccupiedPaperAP cut x.1 route) •
        Paper.adjoint (actualOccupiedPaperTransport X x.1 route)
    else 0
  lift _ _ p := fun i => (stride : ℤ) * actualMBoxOffset m L p i
  reads x _ p :=
    (actualOccupiedPaperReadList x.1 (actualMBoxRoute m L p)).flatMap readMap
  weight _ _ p := Real.exp (a*stride*(actualMBoxRoute m L p).length)
  weight_nonneg _ _ _ := (Real.exp_pos _).le
~~~
Imports/namespace same ActualOccupiedCountableCompressionColorBank432 and exact LiftVector/Step names. At first compound MID stride1 in these spin path units, actual readMap expands every primitive MID read to its complete physical fine hard2/copy/repair dependency roster; gauge fine path length factor2 for true cover. AP factor on MID once. Fixed m=4 source coincides previous after obvious equality, variable actual m not inferred. Scalar flat free corrector and band symbol must now use actual cumulative filter product h_{L_t}(M_{t,N}q)^{m_t}, exact prior D01 target-hard-two-actual-increasing-spin-history-retained-primitive-bank-source-dec31.md; existing actualSpinCompressionCorrectorBank 1 L uses previous fixed-four-box family, not adequate for m or variable history just by relabeling. Need construct exact free cell symbols and corrector with this actual S+actual cumulative P,H, then all compression residual, KT/Ep/Eh, graph/contour use that literal family, not old fixed4. First ratio may be fixed ordinary m=4 if actual original fixed-ratio selection; increasing schedule first m_N≥5 must remain actual.

## 3. Quantitative finite source not inferred from these local defs

Actual first compound selected fine rows, active/frozen covariance and all true raw stencils already available source-only. Existing ActualFullSelectedVectorGuardedMagnitudeIntegrated432 and ActualManyForwardIntactOwnFullSelectedIntegrated432 exact all-output selected receiver no #targets, h variable rates with unique real seed and own profile. Need bind to corrected first physical Q/V/Regions complete read/primitive family above, including same held waveform and all same chart structural live (not only signed W nonzero), actual first + inherited scalar/graph true local zero, raw mixed 2/4/8 finite sources of Step22. Current files aren't corrected yet; do not claim actual full typed path integration. This note narrows concrete source changes required, no native replay.


## 4. Actual increasing first common correction (special bare MID, actual m not fixed4)

Use direct D01 ActualIncreasingSpinHistory, actualIncreasingSmoothColorS, actualIncreasingBandColorProjectionBank, actualIncreasingCompressionCorrectorBank, actualIncreasingCellEp/Eh from prior note target-hard-two-actual-increasing-spin-history-retained-primitive-bank-source-dec31.md §§2–4. For the true first step h=.bare, output .extend .bare L m hL, and crucially P0/P1 must remain exact actual bare grouped WILSON sign (actualFirstColorP). Do not use ordinary transported free-band curved correction for the bare physical field merely because same flat symbol. Here is the full direct first Neumann specialization, not a generic matrix witness:
~~~lean
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
variable {N M : ℕ+} {Read : Type}
variable (L m : ℕ) (hL : 0<L)
variable (X : Paper.GaugeField N) (Ustar : Paper.GaugeField M)
variable (cutF : Paper.Lattice N) (cutC : Paper.Lattice M)
variable (η K a : ℝ)
variable (readX : (Paper.Lattice N × Fin 4) → List Read)
variable (readC : (Paper.Lattice M × Fin 4) → List Read)

def actualIncreasingFirstS : ActualCountableColorPath (SpinSite N) (SpinSite M) Read :=
  actualIncreasingSmoothColorS L m X cutF readX 1 a

def actualIncreasingFirstH : ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  actualIncreasingBandColorProjectionBank
    (.extend .bare L m hL) Ustar cutC η K readC L a

def actualIncreasingFirstPaired (z ζ : ℂ) :
    ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M) where
  raw := actualCompressionProductBank
    (actualIncreasingFirstS L m X cutF a readX)
    (actualFirstColorP X cutF a readX)
    ActualCountableColorPath.one
    (actualIncreasingFirstH L m hL Ustar cutC η K a readC)
    z ζ (actualIncreasingCompressionCorrectorBank .bare L m hL ζ X cutF readX a)
  flat := actualCompressionProductBank
    (actualIncreasingFirstS L m (fun _=>1) cutF a readX)
    (actualFirstColorP (fun _=>1) cutF a readX)
    ActualCountableColorPath.one
    (actualIncreasingFirstH L m hL (fun _=>1) cutC η K a readC)
    0 ζ (actualIncreasingCompressionCorrectorBank .bare L m hL ζ (fun _=>1) cutF readX a)
  shape _ _ := Equiv.refl _
  sameLift _ _ _ := rfl

def actualIncreasingFirstInverse (z ζ : ℂ) :
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read :=
  actualCompressionCountableInverse
    (actualIncreasingCompressionCorrectorBank .bare L m hL ζ X cutF readX a)
    (actualCompressionGroupedResidual
      (actualIncreasingFirstPaired L m hL X Ustar cutF cutC η K a readX readC z ζ)
      L X readX a)

def actualIncreasingFirstKT (z : ℂ) :
    ActualCountableColorPath (SpinSite N ⊕ SpinSite M) (SpinCompression N M) Read :=
  actualColorKT
    (actualIncreasingFirstS L m X cutF a readX)
    (actualFirstColorP X cutF a readX)
    ActualCountableColorPath.one
    (actualIncreasingFirstH L m hL Ustar cutC η K a readC)
    (actualIncreasingFirstInverse L m hL X Ustar cutF cutC η K a readX readC z 0) z

def actualIncreasingFirstRawPrimitive
    (Vs : Paper.GaugeField N) (readVs : (Paper.Lattice N × Fin 4) → List Read)
    (z : ℂ) : ActualPhysicalWickPrimitiveBank N M Read :=
  actualBuildPhysicalWickPrimitives
    (actualIncreasingFirstS L m X cutF a readX)
    ActualCountableColorPath.one (actualFirstColorP Vs cutF a readVs)
    (actualIncreasingFirstH L m hL Ustar cutC η K a readC)
    (actualIncreasingFirstKT L m hL X Ustar cutF cutC η K a readX readC z) z

end Step17Source.Occupied.Marked
~~~
Lean section argument omission: actualIncreasingFirstS uses only L,m,X,cutF,a,readX; H uses L,m,hL,Ustar,cutC,η,K,a,readC. If prior D01 lexical name/argument order differs, use exact elaborated declarations once available. The P argument of actualBuildPhysicalWickPrimitives used ONLY for its incoming P/Pc fields (M0 depends S/B/KT, KT already same-X P0). Thus this definition directly solves distinct incoming P1 without mutating compression. Actual first input B=1 graph exactly zero. Grouped sharp free ends: copy actualFreeParticleEndBank/HoleEndBank with m and coefficient actualFreeEndFourier (actualIncreasingCellEp .bare L m hL) / Eh, same literal route, AP and X. Then raw actualIncreasingFirstRawPrimitive at X,Vs and raw flat at X=Vs=Ustar=1, wave0, identical shape; use actualGroupedEndDifference on Ep/Eh, add direct matching variable free end. P/Pc remain P1, no subtraction of incoming argument; all weights actual. Graph raw actualColorOutputGraph using same actualIncreasingFirstS/H/KT and actual stationary C_out(Gout,H), flat same variable family Gout.scale0 and wave0. Grouped flat subtraction same L lifted output. Contour actualIncreasingFirstInverse(z,ζ), fixed path shape wave/ζ, then original log root minus half trace. No new numerical flat coefficient family.
This is concrete source for the first variable-history primitive after importing D01 actual increasing history definitions, not heavy replay or actual integrated all-source coefficient proof. Quantitative complete path series, same held true seed/Rows/Windows and all live source still required. Actual ordinary increasing variant likewise must use P0 from X in KT and B0 C(X), P1 from Vstar in actualBuildPhysicalWickPrimitives. Do not accidentally use P1 to build B0. 


## 5. Literal complete finite Step22 physical word roster

For required 2/4 charged and 2/4/8 odd words, or their actual finite label combinations, no need arbitrary multilinear high source types. Original RawMarkedTerm/markerTerms/wordTerms_eval from ActualFirstRawMarkedRoster432 already carry scalar and ORDERED native spin list, incl -6. Direct complete color expansion of actual Paper.latticeField at each fixed literal ordered site below (source-only; adapt simp lemma names on replay). It supplies actual raw polynomial, not Fock/centered equality per marker.
~~~lean
import ActualFirstRawToCenteredPaired432
import ActualFirstCompactMixedStrength432

noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N : ℕ+}

def literalLabelTerms (x : Paper.Lattice N) : Paper.Field → List (RawMarkedTerm N)
  | .bilinear u => markerTerms (.bilinear x u)
  | .strength μ ν α =>
      (List.finRange 3).flatMap fun a => markerTerms (.strength x μ ν α a)

theorem literalLabelTerms_eval (U : Paper.GaugeField (N*2))
    (x : Paper.Lattice N) (l : Paper.Field) :
    rawTermSum (literalLabelTerms x l) U = Paper.latticeField x U l := by
  cases l with
  | bilinear u =>
    rw [literalLabelTerms,markerTerms_eval]
    simp [markGaugeFactor,markHeldSpin]
  | strength μ ν α =>
    simp [literalLabelTerms,rawTermSum,markerTerms,RawMarkedTerm.eval,
      Paper.latticeField,List.map_flatMap,List.sum_flatMap,List.sum_ofFn,List.finRange]

def literalWordTerms : List (Paper.Lattice N × Paper.Field) → List (RawMarkedTerm N)
  | [] => [⟨fun _=>1,[]⟩]
  | (x,l)::q => (literalLabelTerms x l).flatMap fun t=>(literalWordTerms q).map (t.join)

theorem literalWordTerms_eval (U : Paper.GaugeField (N*2))
    (q : List (Paper.Lattice N × Paper.Field)) :
    rawTermSum (literalWordTerms q) U =
      (q.map fun xl=>Paper.latticeField xl.1 U xl.2).prod := by
  induction q with
  | nil=>simp [literalWordTerms,rawTermSum,RawMarkedTerm.eval]
  | cons xl q ih=>
    rcases xl with ⟨x,l⟩
    rw [literalWordTerms,rawTermSum_product,literalLabelTerms_eval,ih]
    rfl
end Step17Source.Occupied.HardTwo
~~~
Then apply actual_full_raw_to_centered_first to the ENTIRE rawTermSum of this literal bank, linear exact phaseMap/reverse/changeForm. For true separated packed test profiles and sufficiently fine N at each fixed selected period, distinct sites in every word automatically (support gaps, equality site means same physical position contradict positive separation). Consequently cross-site raw contacts vanish identically; own -6 center is already handled by whole map, never subtract again. For selected branches containing strength labels, scalar gauge factors shared with complete physical color contribution, independent of bilinear contact scalar branch. There are at most 3^kS 49^kB literal input terms; kS,kB bounded by8, finite constant permissible here, no dependence on N, output count, number of selected paths, or real seed count. Resolve normalized physical label combination by exact finite row weights in T.read BEFORE this roster; same physical microscopic Z_N fixed. Use one actual top source per external position, independent square-zero label, no independent vacuum. This is genuine finite raw supplier; still bind its complete actual held path/owner/Regions generator and root-integrated rates rather than substitute finite count for those estimates.


Final review scope: D01 accepts same-X/P1 helper and m scalar; full variable first/higher corrector, chosen source and native replay separate.
