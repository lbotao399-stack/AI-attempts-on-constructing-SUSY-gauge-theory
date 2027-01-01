import SectorGap.PairEstimate
import LatticeOpen.Massless
import SectorGap.RegistryScalar
import SectorGap.Threshold
import SectorGap.FourCharges
import SectorGap.Response
import SectorGap.FullResponse
import SectorGap.Exhaustion
import SectorGap.Particles
import SectorGap.Disjoint
import LatticeDag.Split.Root
import SectorGap.TwoTransfer
import SectorGap.Sea
import SectorGap.Couplings
import SectorGap.GridEnergy
import SectorGap.UVCluster
import SectorGap.UVBuild

/-!
# The conditional theorem being checked

The common scale and label are chosen before the quantified selection.
The signs lie over a single limit and its disintegration. The smallest
joint short-distance test uses three entries of mixed two-point functions.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Filter Set GoT LatticeGap LatticeDag

namespace SectorGap

-- Use the same Borel structure as the indicated vacuum value in Scalar.
local instance (priority := 2000) standardVolumeSpace : MeasurableSpace E4 :=
  EuclideanSpace.instMeasurableSpaceReal (Fin 4)

/-- The vacuum reading of the same label in every closed band
up to the specified threshold. -/
def ScalarCut (T : Theory) (V : T.L) (b z : ℂ) (e : ℝ) : Prop :=
  ∀ (K : T.U.Calculus) t, t ∈ Icc (0 : ℝ) e → ∀ f : Test,
    K.read ({p : E4 | p 0 ∈ Icc (0 : ℝ) t}.indicator 1) (T.field V f T.Ω : T.H) =
      ((b * z) * ∫ x, f x) • (T.Ω : T.H)

/-- The very same cutoff, not a new existential from the smooth
inequality, reads the physical component of the plus field. -/
def CheckedSector (T : Theory) (V : T.L) (b z ξ : ℂ) : Prop :=
  Nonfree T ∧ Value T z ∧ z^2 = ξ ∧ V = b • T.φ ∧
    ∃ (h : SYM T) (A : Continuum T) (e : ℝ) (c : ℂ), NativeWitness h A e ∧ Terminal A.M.Z e ∧ Charges.Four A e ∧
        (SectorPurity.Extreme T ∧ SectorPurity.Parts T) ∧ OddExcitation T e ∧
        (Measured T ∨ Ready T → ∃ r, Witness h A r ∧ Charges.Four A r ∧ OddExcitation T r ∧
          ScalarCut T V b z r ∧ ∀ v, A.M.J.cut e v = A.M.J.cut r v) ∧
        c ≠ 0 ∧ T.star T.φ = c • T.φb ∧
        c * (CompactChart.chart A.M h).mean A.M.s = conj z ∧
        (c * (CompactChart.chart A.M h).mean A.M.s)^2 = conj ξ ∧
        (conj b * c) * (CompactChart.chart A.M h).mean A.M.s = b * z ∧
        PointSignal A V (b * z) ∧ ScalarCut T V b z e ∧
        PhysicalSource h A V (conj b * c) (b * z) (b^2 * ξ) ∧
        AtRegistry h A V (b*z) (b^2 * ξ) e

/-- Keep both representations at one positive physical threshold. -/
def AtThreshold (T : Theory) (V : T.L) (b z : ℂ) (d : ℝ) : Prop :=
  ∃ (h : SYM T) (M : Continuum T), NativeWitness h M d ∧ Terminal M.M.Z d ∧ Charges.Four M d ∧
    OddExcitation T d ∧ ScalarCut T V b z d

def OppositePair (v : Vacua) (A : Set v.Λ) (V : Label) (b : ℂ) (z : v.Λ → ℂ) : Prop :=
  ∃ a ∈ A, ∃ t ∈ A, 0 < (b * z a).re ∧ (b * z t).re < 0 ∧ b * z t = -(b * z a) ∧
    ∃ d > 0, AtThreshold (v.T a) (v.read a V) b (z a) d ∧
      AtThreshold (v.T t) (v.read t V) b (z t) d

/-- The E4 threshold is the one reading the microscopic field in each
sector. The two distinguished representatives have positive and negative
real parts, respectively. The two level sets each carry probability 1/2. -/
def Application {P : Programme} (X : LatticeGap.Xi.Auxiliary P) (s : Selection P.R)
    (b : ℂ) (V : Label) (δ : ℝ) : Prop :=
  ∃ (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ), RingAt (P.limit s).T S ξ ∧ ξ ≠ 0 ∧
    (ExtraGround (P.limit s).T ∧ ¬ MassGap (P.limit s).T) ∧
    δ ≤ (b^2 * ξ).re ∧ PairRead X s (b^2 * ξ) ∧
    ∃ D : Decomposition (P.limit s).T, Decomposes D ∧ ∃ G,
      let v := family (P.limit s) D G
      IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v ∧
      IsLatticeLimit ((zeroRen X).sub s.p s.c s.hp s.hc) v ∧
      ∃ (z : v.Λ → ℂ) (σ : Label → Label) (A : Set v.Λ),
        MeasurableSet A ∧ (∀ᵐ a ∂v.μ, a ∈ A) ∧ (∀ W, OnSet v A W) ∧
        (∀ a ∈ A, InSector v σ a ∧ CheckedSector (v.T a) (v.read a V) b (z a) ξ) ∧
        Oriented v.μ A (fun a => b * z a) δ ∧
        Broad v.μ v.T A (fun a => b * z a) ∧
        ((b^2 * ξ).re : ℂ) = b^2 * ξ ∧ Response X s V δ (b^2 * ξ).re ∧
        ProfileTest X s V δ (b^2 * ξ).re ∧ Calibrated P s b V δ (b^2 * ξ).re ∧
        RealValues v.μ A (fun a => b * z a) (Real.sqrt (b^2 * ξ).re) δ ∧
        SeparatedRepresentations v A (fun a => b * z a) ∧ OppositePair v A V b z

def Conclusion {P : Programme} (X : LatticeGap.Xi.Auxiliary P) : Prop :=
  Nonempty (Selection P.R) ∧ Agrees P.R (zeroRen X) ∧
  (∃ b V δ, FixedPlus X b V δ ∧ ∀ s, Application X s b V δ) ∧
  FinalNonfree ∧ SmallMass X

/-- The outstanding programme estimates and the running test.
No additional continuum or spectral hypothesis enters here. -/
def Data {P : Programme} (X : LatticeGap.Xi.Auxiliary P) : Prop :=
  ∃ E D n o, SectorPart P E D X n o ∧
    ((Point.Only E ∧ (AxisTest.Signal (zeroRen X) n ∨ Point.Two (zeroRen X)) ∧
      RingSplit.ExpansionBound P) ∨
      (Point.All E ∧ Point.Regulator (zeroRen X)))

section
open GoT.Theory LatticeGap.Xi BoundsSplit FieldNodes Split NameList Construct

/-- Modify `LatticeDag.SmallLattice` by using a finite cover for
the insertion. LatticeMove and Recon prove the four translation laws
and the ordered kernel. -/
structure WordInputs (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- choices
  renorm : OneMap.Renorm X D
  list : ListConditions n
  -- words on the large torus
  prescription : (Ordered.Contact D o ∧ Ordered.MassComparisonO o.R o.z (o.notes D)) ∨
    (LatticeOpen.Massless P D o ∧ Ordered.ContactIsLower (tr := massless P.tr)
      D.G D.R D.z (Ordered.atZero o.R0) o.z0)
  filled : Ordered.FilledCellsO (o.notes D)
  reflection : Ordered.ReflectionPositiveO (o.notes D)
  many : Ordered.ManyFieldsO (o.notes D)
  rotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  flux : Energy.FluxFormulaHalf D n
  ward : Ordered.WardBesideHalf P o.R n
  -- the small torus
  pair : MomentTest.Moments X
  periodic : PeriodBaire.Moments X
  paired : Fit.Paired X

namespace WordInputs

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} (u : WordInputs P op D X n o)

include u in
theorem contact : Ordered.Contact D o :=
  u.prescription.elim And.left (fun h => h.1.contact h.2)

include u in
theorem mass : Ordered.MassComparisonO o.R o.z (o.notes D) :=
  u.prescription.elim And.right (fun h => h.1.massComparison)

end WordInputs

#print axioms SectorGap.WordInputs.contact
#print axioms SectorGap.WordInputs.mass

open RingSplit.FreeModel (freeM)

/-- The remaining hypotheses on the functions made by LatticeDag. -/
structure PointInputs (P : Programme) (E : Euclid P) (n : Names) : Prop where
  labels : Energy.Choice P.tr → Energy.BoxFlux P n → RotationsOnLabels E
  der : Derivatives P E

/-- The other limit inputs. Recon derives OuterDecayHalf from
the chosen fields and SmallCluster from the expansion bound on exactly this limit. The short-distance test uses
finite combinations of translates in the mixture. -/
structure TheoryInputs (P : Programme) (E : Euclid P) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- charges
  stress : WardLabels.StressWard P
  spin : CurrentSpinHalf P
  square : RSquareHalf P
  half : Action.HalfMultiplet P
  -- the ring relation
  charge : RingSplit.LatticeCharge X E n
  frame : RingSplit.ShortDistanceFrame freeM P
  expand : RingSplit.ExpansionBound P
  ranks : UV.MixedRanks P

/-- The hypotheses after the construction of separated words and
after the choice of limit theories, in that order. -/
structure Remaining (P : Programme) (op : Selection P.R → Moves) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  points : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → PointInputs P ⟨opsOf op, G⟩ n
  limit : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → ∀ t : Selection P.R → Mixture,
    Chosen (withLimit P t) ⟨opsOf op, G⟩ → Named (withLimit P t) n → Action.Supplied (withLimit P t) → TheoryInputs (withLimit P t) ⟨opsOf op, G⟩ (auxOf X t) n (fieldsOf o t)

end

/-- Three entries or a general time-axis matrix serve both the anomaly
and running. An independent anomaly probe can also be combined with one
of two running tests. Each option concerns exact mass-zero ordered words. -/
def Blueprint {P : Programme} (X : LatticeGap.Xi.Auxiliary P) : Prop :=
  (∃ op D n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ WordInputs P op D X n o ∧
    Remaining P op X n o ∧
      (AxisTest.Signal (zeroRen X) n ∨ (Probe.Paths (zeroRen X) n ∧
        (Point.Two (zeroRen X) ∨ Point.Regulator (zeroRen X)))))

/-- One actual family with the strengthened properties. -/
def At (tr : Trajectory) : Prop :=
  ∃ (R : Renormalization tr) (v : Vacua), IsLatticeLimit R v ∧
    ∀ᵐ a ∂v.μ, Good (v.T a) ∧ Nonfree (v.T a)

def AtZero (tr : Trajectory) : Prop :=
  ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    At ((BoundsSplit.massless tr).sub p c hp hc)

/-- Keep the first cutoff sequence fixed over the whole interval.
The mass in P may be chosen after thinning. The second limit inside
Application is always at mass zero. -/
def Completed (fam : CouplingFamily) (a : ℝ) (j l : ℕ) (c : ℕ → ℕ) (hc : StrictMono c) : Prop :=
  ∃ (p : ℕ → ℕ) (hp : StrictMono p) (P : Programme), Fitted fam a p c hp hc P ∧
    ExplicitLattice P.tr j l ∧ Energy.Choice P.tr ∧
    ∃ X : LatticeGap.Xi.Auxiliary P, Data X ∧ Conclusion X

/-- A closed research target. No proof of a lattice estimate is part
of the input to this proposition. Its name is local to this check. -/
def PhysicalTarget : Prop :=
  ∃ (j l : ℕ) (P : Programme) (X : LatticeGap.Xi.Auxiliary P)
    (b : ℂ) (V : Label) (δ : ℝ),
    ExplicitLattice P.tr j l ∧ FixedPlus X b V δ ∧ Agrees P.R (zeroRen X) ∧ SmallMass X ∧
    Nonempty (Selection P.R) ∧ ∀ s, Application X s b V δ

def Outcome (fam : CouplingFamily) (G : ℕ → ℝ → Prop) (j l : ℕ) : Prop :=
  PhysicalTarget ∧ (∃ (c : ℕ → ℕ) (hc : StrictMono c), ∀ᵐ a ∂volume.restrict fam.I,
      a ∈ fam.I ∧ (∀ n, G n a) ∧ Completed fam a j l c hc) ∧
  (∀ᵐ a ∂volume.restrict fam.I, AtZero (fam.tr a)) ∧
  FinalAE ∧ FinalMassless ∧ FinalNonfree

/-- The assumptions at a good coupling on the explicit lattices.
The initial family supplies the box estimates. -/
def Assemble (input : ∀ {P : Programme}, LatticeGap.Xi.Auxiliary P → Prop) : Prop :=
  ∀ {fam : CouplingFamily} {j l K : ℕ}, Energy.Lattices fam j l → 0 < K →
    ∀ (S : Energy.Disk fam) {C : ℝ} (h₀ : 0 < C) (hI : fam.lo + C < fam.hi)
      {W : ℕ → ℕ → ℂ → ℂ}, Energy.Formulas S W →
    EnergyGrid.Local S l K C →
    ∀ {G : ℕ → ℝ → Prop},
    (∀ n, ∀ᵐ a ∂volume.restrict (Energy.cut fam h₀ hI).I, G n a) →
    (∀ a ∈ (Energy.cut fam h₀ hI).I, (∀ n, G n a) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
      Energy.Choice ((fam.tr a).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr a).sub p c hp hc) (fun i N => S.w a (p i) (c N)) →
        ∃ P : Programme, Fitted fam a p c hp hc P ∧ ∃ X : LatticeGap.Xi.Auxiliary P, input X) →
    Outcome (Energy.cut fam h₀ hI) G j l

/-- Only the family, word, limit and regulator hypotheses. The
all-weight comparison of the free models has been proved separately. -/
def Claim : Prop := Assemble Blueprint

end SectorGap
