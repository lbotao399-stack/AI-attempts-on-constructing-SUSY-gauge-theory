import YM.CF.Vp929.Ladder.Bare

/-! A common physical top density may be used instead of the reference hard
launch. This candidate adds a separate theorem without changing old callers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Ione Beau Haro Cascade Fief VolumeRate
open scoped Mew

namespace Branch
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group} {V : Grace K R L}
  {d : ℝ} {m m' B : Side} {U : Grasp V.U B d} {W : GivenX V U}
  {x x' : ℝ} {N0 k k' : ℕ} (P : Prescription R B)

/-- A physical start law indexed only by the physical top mesh and real
bare coupling. In particular it cannot depend on the running threshold,
the elected Month, or tags outside the raw field reading. -/
abbrev Reference (B : Side) := (s : Side) → ℝ → Orbit (mid s B) → Phys (mid s B)

/-- The branch represents the chosen fixed reference law at every real bet. -/
def RepresentsReference (A : Branch W m k x N0) (ref : Reference B) : Prop :=
  ∀ b, A.RealQ b → denZ (A.gram P b k) U (A.loom k) =ᵐ[city _]
    ref (Vale.mesh m R.L k) (b.read k).re

private lemma sameReference {F : GramM (mid m B)} {F' : GramM (mid m' B)}
    {T : Loom (mid m B)} {T' : Loom (mid m' B)} (u : m=m')
    {β β' : ℝ} (v : β=β') (ref : Reference B)
    (hf : denZ F U T =ᵐ[city _] ref m β)
    (hf' : denZ F' U T' =ᵐ[city _] ref m' β') : Same U u F T F' T' := by
  subst m'
  subst β'
  exact hf.trans hf'.symm

/-- Top comparison follows from equal physical mesh and equal fitted real
bare coupling. No hard `Vale.launch` or threshold retag appears. -/
lemma commonTopReference {A : Branch W m k x N0} {A' : Branch W m' k' x' N0}
    {b : Bet k} {b' : Bet k'} {l : ℕ} (u : Under A.toSpine A'.toSpine l)
    (h : A.RealQ b) (t : A'.RealQ b')
    (e : ∀ i≤k,b.read i=b'.read (i+l)) (ref : Reference B)
    (H : RepresentsReference P A ref) (H' : RepresentsReference P A' ref) :
    Same U u.top (A.gram P b k) (A.loom k) (A'.gram P b' k') (A'.loom k') :=
  sameReference (U:=U) u.top (congrArg Complex.re ((e k le_rfl).trans (congrArg b'.read u.height))) ref (H _ h) (H' _ t)

/-- The actual complex-pair startup evaluated at the physical real beta.
It is determined by the Branch.start function and Month, not by a chosen
solution or a terminal GramM. -/
def startLaw (A : Branch W m k x N0) (β : ℝ) : GramM (cell m B R.L k) :=
  construct (A.T.a k) (V.L.path 0) K.top.clip (vanilla _) β
    (A.start (β : ℂ)).1 0

lemma gram_topLaw (A : Branch W m k x N0) {b : Bet k} (h : A.RealQ b) :
    A.gram P b k = startLaw A (b.read k).re := by
  rw [gram_top]
  unfold startLaw
  rw [h.coeRe k le_rfl]

/-- A chosen top law must prove the concrete full-density reference equality
at every real beta on the native FleetS stratum. The strict regular mask
and strict flag convention differ on threshold equality, so no identity
there is asserted. The native threshold-null condition turns this into an
AE equality, not a law fitted to the selected solution. -/
structure ReferenceStart (A : Branch W m k x N0) (ref : Reference B) : Prop where
  isle : Rue.IsleB SU.group (A.T.a k).threshold
  exactTop : ∀ (β : ℝ) (y : Orbit (cell m B R.L k)),
    Rue.FleetS (A.T.a k).threshold y.1 →
      denZ (startLaw A β) U (A.loom k) y = ref (Vale.mesh m R.L k) β y

lemma represents_of_referenceStart (A : Branch W m k x N0) (ref : Reference B)
    (h : ReferenceStart A ref) : RepresentsReference P A ref := by
  intro b hb
  rw [gram_topLaw P A hb]
  exact (ae_fleet h.isle).mono (fun y hy=>h.exactTop _ y hy)

/-- Every admitted real beta has an envelope of the actual native density
on ALL raw Orbit fields. This uses native Ward/Cost and Roof, independently
of the FleetS comparison to the physical Wilson reference. -/
lemma nativeStartEnvelope {N : Side} {J : Robes N V W} {q : Chi}
    {h delay : ℝ} {D : ℝ → ℝ} {A : Branch W m k x N0}
    (a : Bon J q h D delay A) (β : ℝ)
    (hb : enters (hat R.L x k) (β : ℂ)) :
    RG.Envelope (denZ (startLaw A β) U (A.loom k)) := by
  unfold startLaw
  let roof := (a.can.cape k).paid
  exact denInt W
    (show Roof _ J.k d J.n (A.loom k) from
      {roof with paid := fun j => (roof.paid j).shrink J.hr.le})
    0 (J.gran.trans (a.can.cape k).size) β 0
    ((a.cap (β : ℂ) hb).1.1.toCost.lot β 0)

/-- Integrability transports to the physical reference by the exact AE
identity. A full pointwise Envelope for the physical reference itself
can alternatively be derived on the compact guarded cutoff support;
we do not infer that stronger claim from AE equality. -/
lemma referenceIntegrable {N : Side} {J : Robes N V W} {q : Chi}
    {h delay : ℝ} {D : ℝ → ℝ} {A : Branch W m k x N0}
    (a : Bon J q h D delay A) (ref : Reference B)
    (H : ReferenceStart A ref) (β : ℝ)
    (hb : enters (hat R.L x k) (β : ℂ)) :
    Integrable (ref (Vale.mesh m R.L k) β) (city (cell m B R.L k)) := by
  obtain ⟨hm,C,hC⟩ := nativeStartEnvelope a β hb
  have hv : Integrable (denZ (startLaw A β) U (A.loom k)) (city (cell m B R.L k)) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  exact hv.congr ((ae_fleet H.isle).mono (fun y hy=>H.exactTop β y hy))

end Branch
end YM.CF.Py.Rate
