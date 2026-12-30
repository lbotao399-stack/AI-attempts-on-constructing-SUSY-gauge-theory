import LatticeOpen.Leaves
import LatticeOpen.Act
import LatticeMove.Grid
import LatticeMove.Seam
import SchwartzKernel.Leaves
import SchwartzKernel.Pair
import PointForm.Product
import SectorRoot.Leaf
import LimitForm.Leaf
import OneVacuum.Leaf
import SectorCharge.Leaf
import RealFlux.Leaf
import TorusSum.Total
import Shell.Leaf
import Shell.Node
import Board.Final
import WardReal.Leaf
import Recon.Proof.Built
import Recon.Proof.TubeFunction
import Recon.Proof.CentralMeasure
import Recon.Proof.SectorFibres
import Recon.Proof.LorentzFixed
import Recon.Proof.AverageClosed
import Recon.Proof.AnalyticMoment
import Recon.Proof.FluxNonneg
import Recon.Proof.FamilyAnalysis
import Recon.Proof.ChargesFromLabels
import Recon.Proof.RegularKernel
import Recon.Proof.SmallCluster
import Recon.Proof.OrderedKernel
import Recon.Proof.OuterDecayHalf
import Recon.Proof.TotalFromCharge
import Recon.Proof.LinearDilation
import Recon.Proof.LatticeTranslation
import Recon.Proof.TorusTranslation
import Recon.Proof.FreeFacts
import Recon.Proof.ScalarStep
import Recon.Proof.SquareNotClosed
import Recon.Compose.QuarterRoot
import Recon.Proof.NullP
import Recon.Proof.Partition
import Recon.Compose.ScalarFamily

/-!
# `Final` from the open leaves

`final_of_open` is `LatticeDag.final_of_lattices` with every proved leaf filled in by its theorem.
-/

noncomputable section

open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct
open LatticeDag.RingSplit.FreeModel (freeM)

namespace LatticeOpen

/-! ## The proved leaves that are closed propositions -/

theorem family : FamilyClosed := ⟨Recon.fluxNonneg, Recon.analyticMoment, Recon.familyAnalysis⟩

theorem vacua : VacuaLeaves where
  lorentz := Recon.lorentzFixed
  central := Recon.centralMeasure
  fibres := Recon.sectorFibres
  charges := SectorCharge.sectorCharges
  vacuum := OneVacuum.sectorVacuum
  localization := SectorRoot.localization
  products := PointForm.productsConverge
  point := PointForm.fieldAtPoint
  form := LimitForm.limitFormBounded
  smearing := SchwartzKernel.jointSmearing
  dense := SchwartzKernel.productsDense
  tube := Recon.tubeFunction

theorem closed : ClosedPart where
  closed := Recon.closedLeaves
  vacua := vacua
  constant := SchwartzKernel.constantPair
  ward := Shell.localWard
  torus := TorusSum.torusSum
  shell := Shell.shellLimit
  real := RealFlux.fluxAtRealTime
  wardReal := WardReal.wardAtRealTime
  average := Recon.averageClosed

theorem small : SmallClosed := ⟨Recon.freeFacts, Recon.scalarStep, Recon.regularKernel, Recon.chargesFromLabels, Recon.totalFromCharge, Recon.linearDilation⟩

/-! ## The proved leaves about one programme -/

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

/-- `OrderedKernel` is not among the open leaves: it follows from the bounds, reflection positivity and `WordRotationO` (`Recon.orderedKernel`). -/
theorem OpenLeaves.kernel (h : OpenLeaves P op D X n o) (g : BoundsSplit.Grid D) (renorm : OneMap.Renorm X D) (choice : Energy.Choice P.tr) (box : Energy.BoxFlux P n) : OrderedKernel P :=
  have b := bounds_of_ordered renorm ⟨g, LatticeMove.gridTranslation_raw D g⟩ h.contact h.filledCells h.reflectionPositive h.massComparison
  have near := near_of_ordered renorm h.contact h.manyFields h.massComparison
  Recon.orderedKernel b (seamTranslation_of_raw g (LatticeMove.seamTranslation_raw D g) renorm.shift.translation) (Recon.latticeTranslation P.R) (wordRotation_of_ordered near (h.wordRotation choice box))

theorem OpenLeaves.lattice (h : OpenLeaves P op D X n o) (g : BoundsSplit.Grid D) (renorm : OneMap.Renorm X D) (list : ListConditions n) : SmallLattice P op D X n o where
  renorm := renorm
  list := list
  translation := LatticeMove.gridTranslation_raw D g
  contact := h.contact
  filled := h.filledCells
  reflection := h.reflectionPositive
  many := h.manyFields
  mass := h.massComparison
  seam := LatticeMove.seamTranslation_raw D g
  mesh := Recon.latticeTranslation P.R
  rotation := h.wordRotation
  kernel := h.kernel g renorm
  flux := h.fluxFormula
  ward := h.wardBeside
  pair := h.twistedPair
  periodic := h.periodicEstimate
  shift := Recon.torusTranslation X

theorem OpenLeaves.points (h : OpenLeaves P op D X n o) (choice : Energy.Choice P.tr) (g : BoundsSplit.Grid D) (l : SmallLattice P op D X n o)
    (q : Recon.Quarter.QuarterConditions P.R n) (G : Selection P.R → Points) (w : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (s : SmoothPoints (P := P) ⟨opsOf op, G⟩) : SmallPoints P ⟨opsOf op, G⟩ n := by
  have a : Words P op o G := ⟨w, s⟩
  exact
    { labels := fun c b => Recon.Quarter.labels_of_quarter choice g l w s (h.latticeRotations G a c b q.maps), der := h.derivatives G a, chess := Board.chessboard P _ }

/-- `SmallCluster` is not among the open leaves: it follows from `ExpansionBound` (`Recon.smallCluster`). -/
theorem cluster_of_expansion {G : Selection P.R → Points} {t : Selection P.R → Mixture} (l : SmallLattice P op D X n o) (w : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (f : LatticeFacts (withLimit P t) ⟨opsOf op, G⟩) (c : Chosen (withLimit P t) ⟨opsOf op, G⟩) (e : RingSplit.ExpansionBound (withLimit P t)) : Decay.SmallCluster (withLimit P t) := by
  have plain : Xi.SeparatedWords P ⟨opsOf op, G⟩ := Ordered.separatedWords_of_ordered (near_of_ordered l.renorm l.contact l.many l.mass) w
  have plain' : Xi.SeparatedWords (withLimit P t) ⟨opsOf op, G⟩ := plain
  exact Recon.smallCluster f c plain' e

/-- `SquareNotClosed` is not among the open leaves: it follows from `ShortDistanceFrame` (`Recon.squareNotClosed`). A proof of `ShortDistanceFrame` must not use the curl identity. -/
theorem square_of_frame {E : Euclid P} (l : LatticeFacts P E) (c : Chosen P E) (m : Named P n) (d : Action.NameDims n) (h : RingSplit.ShortDistanceFrame freeM P) : Ring.SquareNotClosed P :=
  Recon.squareNotClosed h (fieldOperators_of_leaves l closed.closed c) (lorentzRestored_of_leaves l closed.closed c)
    fun s _ => (Action.dims_of_names (built l closed.closed c s) (m s) d).2.2

open LatticeDag.Ordered in
/-- The words at gluino mass 0 have the same limit, by the comparisons for ordered fields. -/
theorem massZero_of_lattice (l : SmallLattice P op D X n o) : Xi.MassZero X := by
  have hC := l.renorm.conventions
  have hz : ∀ i N V, D.z i N V 0 = 0 := fun i N V => (hC.linear i N V).map_zero
  have hs := fun i N V (c : ℂ) f => (hC.linear i N V).map_smul c f
  have many : FieldNodes.ManyFields D := manyFields_of_ordered (D := o.notes D) hz l.contact.zero l.many
  have mass : MassComparison P.R (tiedScalar P.R D) D := massComparison_of_ordered (D := o.notes D) l.contact.massive l.contact.zero l.mass
  exact massZero_of_near (atZero_eq l.renorm.atZero) (near_massZero (LatticeMap.vacuumNonzero P) (vac_zero P) hC.span (tiedScalar_smul P.R D hs) hs mass (bounded_many many))

/-- `PeriodicDerivative` and `NullInP` are not among the open leaves: both are cases of `NullOnP` (`Recon.periodicDerivative_of`, `Recon.nullInP_of`). -/
theorem torus_of_null {G : Selection P.R → Points} {t : Selection P.R → Mixture} (l : SmallLattice P op D X n o) (w : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (f : LatticeFacts (withLimit P t) ⟨opsOf op, G⟩) (c : Chosen (withLimit P t) ⟨opsOf op, G⟩) (h : Recon.NullOnP (auxOf X t)) :
    PeriodicDerivative (auxOf X t) ⟨opsOf op, G⟩ ∧ Xi.NullInP (auxOf X t) := by
  have plain : Xi.SeparatedWords P ⟨opsOf op, G⟩ := Ordered.separatedWords_of_ordered (near_of_ordered l.renorm l.contact l.many l.mass) w
  have plain' : Xi.SeparatedWords (withLimit P t) ⟨opsOf op, G⟩ := plain
  have m0 : Xi.MassZero X := massZero_of_lattice l
  have m : Xi.MassZero (auxOf X t) := m0
  exact ⟨Recon.periodicDerivative_of h f closed.closed c, Recon.nullInP_of h f closed.closed c plain' m⟩

/-- `ChargesAct` is not among the open leaves: it follows from `ShortDistanceFrame` (`Act.lean`). -/
theorem OpenLeaves.after (h : OpenLeaves P op D X n o) (choice : Energy.Choice P.tr) (g : BoundsSplit.Grid D) (l : SmallLattice P op D X n o)
    (q : Recon.Quarter.QuarterConditions P.R n) : AfterWords P op X n o where
  points := h.points choice g l q
  limit G w s t c m u := by
    have a : Theories P op n o G t := ⟨⟨w, s⟩, c, m, u⟩
    have f := facts_of_words choice g l (h.points choice g l q) w s
    have f' : LatticeFacts (withLimit P t) ⟨opsOf op, G⟩ := ⟨f.points, f.trans, f.rot, f.der, f.refl, f.bound⟩
    have act := chargesAct (P := withLimit P t) (E := ⟨opsOf op, G⟩) f' closed.closed c small.facts (h.shortDistanceFrame G t a)
    have notClosed := square_of_frame (P := withLimit P t) (E := ⟨opsOf op, G⟩) f' c m l.list.dims (h.shortDistanceFrame G t a)
    have cluster : Decay.SmallCluster (withLimit P t) := cluster_of_expansion l w f' c (h.expansionBound G t a)
    -- before the limit theories are used for charges: the flux of `J` vanishes at zero vacuum energy
    have b := bounds_of_ordered l.renorm ⟨g, l.translation⟩ l.contact l.filled l.reflection l.mass
    have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
    have pa := ((h.points choice g l q G w s).labels choice box).full_turn
    have lr := h.latticeRotations G ⟨w, s⟩ choice box q.maps
    have spin := Recon.Quarter.spin_of_quarter (P := withLimit P t) (E := ⟨opsOf op, G⟩) f' closed.closed c m l.list.dims ⟨lr.quarter, lr.reflected⟩ q.current
      (h.halfMultiplet G t a) (h.shortDistanceFrame G t a)
    have outer : Ordered.OuterDecayHalf (withLimit P t) o.R n :=
      Recon.outerDecayHalf (P := withLimit P t) (E := ⟨opsOf op, G⟩) w f' (built f' closed.closed c) (fun _ => rfl) pa m l.list.mirror l.list.odd l.ward
    have torus := torus_of_null l w f' c (h.nullOnP G t a)
    exact
      { outer := outer, loc := torus.1, null := torus.2, same := h.sameExpansion G t a, stress := h.stressWard G t a
        spin := spin, square := h.rSquareHalf G t a, half := h.halfMultiplet G t a, act := act
        small := cluster, running := h.runningWitness G t a, charge := h.latticeCharge G t a
        frame := h.shortDistanceFrame G t a, notClosed := notClosed, expand := h.expansionBound G t a, sectors := h.sectorFreeLimit G t a
        equations := equations_of_frame (P := withLimit P t) (E := ⟨opsOf op, G⟩) f' closed.closed c (h.shortDistanceFrame G t a) }

/-- **`Final` from the open leaves.** The open leaves are the fields of `est` and of `OpenLeaves`. All other hypotheses fix the data: the lattices (`lat`), the partition functions on the complex disk
(`S`, `form`), the range of the coupling (`h0`, `hI`), and for almost every coupling a programme on a thinning with the conditions `Renorm` and `ListConditions` on its fields and names.
The leaf `OnePoint` of `final_of_lattices` is replaced by `ScalarShift` (`Recon.OnePt.onePoint`), which needs `4 C₁` in `hI` instead of `C₁`. -/
theorem final_of_open {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Recon.ScalarEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ OpenLeaves P op D X n o) : Final := by
  refine final_of_lattices lat hK S h0 (Recon.room h0 hI) form (est.strong lat hK h0 hI form) Recon.partitionHolomorphic family closed small cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, h⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  have g := ex.grid a
  have la := h.lattice g r li
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, la, h.after (choice_of_massless e (ch.sub hp' hc')) g la q⟩

end LatticeOpen
