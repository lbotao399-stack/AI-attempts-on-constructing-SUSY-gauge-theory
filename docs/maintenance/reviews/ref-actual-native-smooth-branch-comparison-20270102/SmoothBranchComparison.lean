import YM.CF.Vp929.Ladder.Bare

/-! Fixed physical terminal source, source candidate; no native replay receipt. -/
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

namespace Branch
variable (P) (A : Branch W m k x N0)

/-- A common fixed physical source, independent of Month and loom tags. The
    cutoff and beta shift are captured in the single parameter rho. -/
abbrev SmoothTerminal (B : Side) := (s : Side) → ℝ → Orbit (mid s B) → Phys (mid s B)

def RepresentsSmooth (rho : SmoothTerminal B) := ∀ b, A.RealQ b →
    denZ (A.gram P b k) U (A.loom k) =ᵐ[city _]
      rho (Vale.mesh m R.L k) (b.read k).re

private lemma sameSmooth (rho : SmoothTerminal B)
    {F : GramM (mid m B)} {F' : GramM (mid m' B)}
    {T : Scree.Loom (mid m B)} {T' : Scree.Loom (mid m' B)}
    (u : m=m') {b b' : ℝ} (v : b=b')
    (hf : denZ F U T =ᵐ[city _] rho m b)
    (hf' : denZ F' U T' =ᵐ[city _] rho m' b') :
    Same U u F T F' T' := by
  subst m'
  subst b'
  exact hf.trans hf'.symm

lemma commonTopSmooth (rho : SmoothTerminal B)
    {A' : Branch W m' k' x' N0} {b b' l}
    (u : Under A.toSpine A'.toSpine l)
    (h : A.RealQ b) (t : A'.RealQ b')
    (e : ∀ i≤k,b.read i=b'.read (i+l))
    (H : A.RepresentsSmooth P rho) (H' : A'.RepresentsSmooth P rho) :
    Same U u.top (A.gram P b k) (A.loom k)
      (A'.gram P b' k') (A'.loom k') :=
  sameSmooth rho u.top
    (congrArg Complex.re ((e k le_rfl).trans (congrArg b'.read u.height)))
    (H _ h) (H' _ t)

end Branch
end YM.CF.Py.Rate

#print axioms YM.CF.Py.Rate.Branch.commonTopSmooth
