import YM.CF.Vp929.Ladder.Bare

/-! Smooth physical top relation for the existing generic native descent. Source candidate only, not a fully replayed amended history. -/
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
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group} {V : Grace K R L}
variable {d : ℝ} {m m' n n' N B : Side} {U : Grasp V.U B d} {W : GivenX V U} {J : Robes N V W} {q : Chi}
  {h x x' delay : ℝ} {C D R0 : ℝ → ℝ} {N0 k k' : ℕ} {P : Prescription R B}

/-- Literal compensated smooth physical raw law, with the SAME trace
cutoff k for every trial and observing period. The removed global face
constant [exp(beta_bare) * k(2)]^(6 V_f) is restored exactly once outside
the compensated native history. No sharp flags predicate. -/
def actualSmoothBareRawJan02 (kfun : ℝ → ℝ) (κ ζ : ℝ)
    (V0 : Orbit (mid m B)) : Phys (mid m B) :=
  let β := ζ-2*κ
  let weight : ℝ := ∏ p : Face (Per (More (mid m B))),
    let g := faceValue V0.1 p
    Real.exp (-β * SU.group.price g) *
      (kfun (Matrix.trace (SU.fund g)).re / kfun 2)
  (weight:ℂ) • changeM U V0.1 babyM

namespace Branch
variable (P) (A : Branch W m k x N0)

/-- The actual start represents the same fixed physical smooth bare law,
not the sharp cap used by the old Represents. -/
def RepresentsPhysicalJan02 (kfun : ℝ → ℝ) (κ : ℝ) : Prop := ∀ b, A.RealQ b →
  denZ (A.gram P b k) U (A.loom k) =ᵐ[city _]
    actualSmoothBareRawJan02 (U:=U) kfun κ (b.read k).re

/-- Exact common physical top equality, after the shared spine side and
bare trial have been identified. The raw weight is independent of
threshold, repair loft, owner registry, and the Month pivot. -/
private lemma sameSmoothBareJan02
    {F : GramM (mid m B)} {F' : GramM (mid m' B)}
    {T T'} (u : m=m') (h : HEq T T') {b b' : ℝ} (v : b=b')
    (kfun : ℝ → ℝ) (κ : ℝ)
    (hf : denZ F U T =ᵐ[city _] actualSmoothBareRawJan02 (U:=U) kfun κ b)
    (hf' : denZ F' U T' =ᵐ[city _] actualSmoothBareRawJan02 (U:=U) kfun κ b') :
    Same U u F T F' T' := by
  subst m' b'; subst_eqs; exact hf.trans hf'.symm

theorem commonTopPhysicalJan02 {A' : Branch W m' k' x' N0}
    {b b' l} (u : Under A.toSpine A'.toSpine l)
    (h : A.RealQ b) (t : A'.RealQ b')
    (e0 : ∀ i≤k,b.read i=b'.read (i+l))
    (kfun : ℝ → ℝ) (κ : ℝ)
    (H : A.RepresentsPhysicalJan02 P kfun κ)
    (H' : A'.RepresentsPhysicalJan02 P kfun κ) :
    Same U u.top (A.gram P b k) (A.loom k) (A'.gram P b' k') (A'.loom k') :=
  sameSmoothBareJan02 u.top (u.height ▸ u.S k)
    (congrArg Complex.re ((e0 k le_rfl).trans (congrArg b'.read u.height)))
    kfun κ (H _ h) (H' _ t)

end Branch
end YM.CF.Py.Rate
