import SelectedSector.CommonSpace
import SelectedSector.CommonAnnulus
import SelectedSector.CollisionWindow
import SelectedSector.PullEquator

/-! The original spectator and coefficient experiments. All
field data are on W. The correlations, labels and transformation
laws of any selected sector are absent from the input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3200000

open NativeOriginalFreeSpectator947
variable {W I : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {P : Module.End ℂ W} {T : SiteData I W}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {L : Type} [Group L] [TopologicalSpace L]
    {Z : ContinuumSector S L (Bool × W)} (N : Laws J Z.fields)
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
    (O : Orbit J M B)
variable (u : CommonSite J P T) (hp : M.a M.z = P)
attribute [local instance] sphere_compact angularHilbert_finite
variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E} {I₀ : Labels b q bar}
    {d m k : ℕ} {tb : TensorBasis W} (w : TensorWindow tb m) (out : Fin k → W)
    {U : Submodule ℂ (NativeCanonicalCoordinates d m k)}
variable {a : L →* Module.End ℂ W} {z : L} {matrix : L →* Module.End ℂ WeylPair}
    {X : L → CartMatrix} {Y₀ : SpinSlots 1 5 →ₗ[ℂ] W} {X₀ : Sites}
variable {α : Type} {ρ : SphereLaw} {G : SphereFlows α}
    {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    {A : AngleModes ρ G E₀} {R : SlotTable E₀ W m}

structure CommonLab (J : Current Q bar s) (a : L →* Module.End ℂ W) (z : L)
    (matrix : L →* Module.End ℂ WeylPair) (X : L → CartMatrix)
    (Y₀ : SpinSlots 1 5 →ₗ[ℂ] W) (I₀ : Labels b q bar) (neutral : Submodule ℂ E)
    (X₀ : Sites) (A : AngleModes ρ G E₀) (R : SlotTable E₀ W m) where
  probes : Type
  site : SiteData probes W
  ward : CommonSite J (a z) site
  basis : TensorBasis W
  spin : CommonSpin a z matrix basis
  slots : TensorWindow basis m
  contains : ∀ i, J.collision Y₀ i ∈ LinearMap.range slots.restore
  orders : ShellOrders (family site) ward.tests X₀.r
  moment : ward.moment basis X₀.r
  d : ℕ
  k : ℕ
  out : Fin k → W
  rows : Submodule ℂ (NativeCanonicalCoordinates d m k)
  covariant : ∀ v ∈ rows, PhysicalCovariance a X slots (nativeCanonicalSlotTensor out v)
  scalar : ∀ v ∈ rows, ScalarRow J I₀ neutral slots out v
  angular : AngularTests ward.tests (family site) slots out rows
  equator : Equator ward.tests (family site) slots A R

variable (h : CommonLab J a z matrix X Y₀ I₀ neutral X₀ A R)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem CommonLab.tests (ha : M.a = a) (hz : M.z = z) (hb : B.matrix = matrix)
    (hx : Z.action.positionEntry = X) (hy : O.R = Y₀) :
    PhysicalTests N O I₀ neutral h.d (pullWindow (N.equiv Z) h.slots)
      (h.ward.exterior N O (by rw [ha,hz])).tests (fun j => (N.equiv Z).symm (h.out j))
      (family (pullSite (N.equiv Z) h.site)) := by
  subst a z matrix X Y₀
  refine ⟨O.window N h.slots h.contains,?_⟩
  apply (h.angular.transport (N.equiv Z) h.slots h.site h.out (h.ward.eval N O rfl)).mono
  intro v hv
  exact (O.common_space N h.ward rfl h.slots h.out h.spin v).mpr
    ⟨h.covariant v hv,h.scalar v hv⟩

#print axioms XuGap.SelectedSector.CommonLab
#print axioms XuGap.SelectedSector.CommonLab.tests
end XuGap.SelectedSector
