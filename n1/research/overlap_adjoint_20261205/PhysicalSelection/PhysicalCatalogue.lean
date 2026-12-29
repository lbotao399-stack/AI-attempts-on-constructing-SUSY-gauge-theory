import PhysicalSelection.PhysicalSeed
import PhysicalSelection.PhysicalCarrier
import PhysicalSelection.GramCount
import XuGap.OriginalRNPhysicalBasisPoincareMetadataAE851
import XuGap.ActualOriginalPhysicalCatalogueDense
import XuGap.ActualCommonRNPhysicalGradeVacuum
import XuGap.ActualCommonRNTrueSlabOddGrade

/-! Input data before taking a central component. The operators O
are bounded slabs. The two scalar limits will be derived separately
from the original normalized two- and four-word observations. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 4200000
set_option maxRecDepth 6200
variable {H W I J G Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group G] [TopologicalSpace G]
    [Encodable I] [Encodable J] {S : JointSpectrum H}
    (F : ContinuumFields S.resolution (Bool × W)) [MeasurableSpace Λ]
    (p : Set Λ → H →L[ℂ] H) (P : ActualCentralPVM (F := F) p)

structure PhysicalCatalogue (I J G : Type) [Encodable I] [Encodable J] [Group G] [TopologicalSpace G] where
  T : ActualOriginalPoincareFiber (L := G) S
  a : G →* Module.End ℂ W
  z : G
  bare : ActualPrimaryBareFiber F T a z
  g : I → G
  hg : DenseRange g
  b : J → Bool × W
  labels : ∀ i : Bool × W, ∃ A : Finset J, ∃ c : G → J → ℂ,
    (∀ j ∈ A, Continuous (fun l => c l j)) ∧
    ∀ l f, (F.smear (i.1, a l i.2) f).act = ∑ j ∈ A, c l j • (F.smear (b j) f).act
  span : ∀ i, ∃ A : Finset J, ∃ c : J → ℂ, ∀ u v : S.resolution.smooth,
    (F.form i).read 0 u v = ∑ j ∈ A, c j * (F.form (b j)).read 0 u v
  f : ℕ → SpaceTest
  hf : ∀ n, HasCompactSupport (⇑(f n) : Momentum → ℂ)
  approx : ∀ t : SpaceTest, HasCompactSupport (⇑t : Momentum → ℂ) →
    ∃ e : ℕ → ℕ, Tendsto (fun n => f (e n)) atTop (𝓝 t)
  test : ∀ f : SpaceTest, Continuous (fun l : G => actualShapePush (T.P l) f)
  mom : Continuous T.G
  pos : Continuous (fun x : G × Momentum => T.P x.1 x.2)
  action : ∀ l U, MeasurableSet U → Commute (p U) (T.W l : H →L[ℂ] H)
  A : ℕ → H →L[ℂ] H
  center : ∀ n U, MeasurableSet U → Commute (p U) (A n)
  regular : ∀ n, Continuous (fun l : G => (T.W l : H →L[ℂ] H) * A n)
  size : ∀ n, ‖A n‖ ≤ 1
  strong : ∀ v : H, Tendsto (fun n => A n v) atTop (𝓝 v)
  zero : ∀ l n, (T.W l : H →L[ℂ] H) * A n * S.cut 0 = S.cut 0
  dense : Dense (↑(F.generated.map S.resolution.smooth.subtype) : Set H)
  trans : ∀ i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) →
    ∀ y : Momentum, ∀ v : S.resolution.smooth,
      S.translate y ((F.smear i f).act v) = (F.smear i (actualTestShift y f)).act (S.translate y v)
  simple : ActualCentralPVMCyclicSimple (F := F) p
  parity : ∀ i, F.parity i = i.1

structure SlabLimits (O : ℕ → H →L[ℂ] H) where
  center : ∀ n U, MeasurableSet U → Commute (p U) (O n)
  grade : ∀ n, F.grade.sign * O n = -(O n * F.grade.sign)
  scale : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ scale n
  c : ℝ
  hc : 0 < c
  limit : ℕ → ℝ
  two : Tendsto (fun n => ‖O n F.vacuum‖^2) atTop (𝓝 c)
  four : ∀ T : ℕ, Tendsto (fun n => ‖S.read (actualPhysicalHeatSymbol ((T:ℝ)*scale n))
    (ContinuousLinearMap.adjoint (O n) (O n F.vacuum))‖^2) atTop (𝓝 (limit T))
  free : Tendsto limit atTop (𝓝 (c^2))

variable {F p} (D : PhysicalCatalogue F p I J G)
    (gen : ∀ j, IsTranslationGenerator S j (F.susy.P j))
    (M : Bool × W → OriginalU06HeatFamily851 S)
    (O : ℕ → H →L[ℂ] H)

def PhysicalCatalogue.groupSeed :=
  originalRNGroupSeed851 (physical_seed F (gen 0)) D.T.W D.g D.A

def PhysicalCatalogue.positions := fun i : I => (D.T.P (D.g i) : Momentum → Momentum)

def PhysicalCatalogue.base :=
  actualCombinedSourceBase (F.vacuum:H) (actualOriginalCatalogueWordRoster F D.b D.f D.hf)
    (fun n => O n F.vacuum)

def PhysicalCatalogue.heatList :=
  originalRNPhysicalHeatSeed851 D.positions (D.groupSeed gen) (M ∘ D.b)

def PhysicalCatalogue.roster :=
  actualOriginalSpectralVectorRoster (S := S) (D.base O) (D.heatList gen M)

variable (h0 : S.cut 0 F.vacuum = F.vacuum) (K : ActualOperators8Labels F)
include P h0 K in
theorem PhysicalCatalogue.centerSeed (n : ℕ) (U : Set Λ) (hu : MeasurableSet U) :
    Commute (p U) (D.groupSeed gen n) :=
  originalRNGroupSeed_center851 _ D.T.W D.g D.A (p U)
    (fun k => physical_seed_center F D.T (gen 0) p P D.dense h0 D.trans K D.bare D.action k U hu)
    (fun k => D.center k U hu) (fun l => D.action l U hu) n

#print axioms XuGap.NativeSchwartz.PhysicalCatalogue
#print axioms XuGap.NativeSchwartz.SlabLimits
#print axioms XuGap.NativeSchwartz.PhysicalCatalogue.groupSeed
#print axioms XuGap.NativeSchwartz.PhysicalCatalogue.positions
#print axioms XuGap.NativeSchwartz.PhysicalCatalogue.base
#print axioms XuGap.NativeSchwartz.PhysicalCatalogue.heatList
#print axioms XuGap.NativeSchwartz.PhysicalCatalogue.roster
#print axioms XuGap.NativeSchwartz.PhysicalCatalogue.centerSeed
end XuGap.NativeSchwartz
