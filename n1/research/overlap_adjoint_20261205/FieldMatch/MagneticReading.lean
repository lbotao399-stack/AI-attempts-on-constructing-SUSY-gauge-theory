import ScalarReading
import ReferenceMean

/-!
# The unshifted coefficient, the physical vacuum and the auxiliary period

The vacuum probe is the separated Euclidean pair up to an ordinary
vanishing error. The same fixed variation acts on the reference primitive.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexOrder
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {Ψ : PointFamily m Λ} (q : Charges g Ψ.grade)
    {φ one : V} {C : MultipletChart Z₀ F}
    {Y I : Type} [AddCommGroup Y] [Module ℂ Y]
    {P : Separated I Y} {S : DottedSpin Y Z}

structure VacuumMatch (C : MultipletChart Z₀ F) (φ one : V) (S : DottedSpin Y Z)
    (P : Separated I Y) (a : I → ℝ → ℂ) (e : Y) where
  pos : I
  embed : Y →ₗ[ℂ] V
  unit : embed e = one
  ev : ∀ y, P.eval pos y = C.point (embed y) Z₀.fields.vacuum Z₀.fields.vacuum
  z : WeylPair
  charge : ∀ y, embed (S.q y) = F.rightHook.q z (embed y)
  Ω : Type
  space : MeasurableSpace Ω
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  displacement : ℝ → Ω → FourMomentum
  pair : vacuum_test C φ μ displacement (a pos)

variable {G₁ E₁ F₁ Y₁ I₁ J₁ : Type} [Group G₁] [MeasurableSpace G₁] [MeasurableMul G₁]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℂ F₁]
    [AddCommGroup Y₁] [Module ℂ Y₁] {P₁ : Separated I₁ E₁} {P₂ : Separated J₁ F₁}
    {M₁ : MovingProbes P₁ (atTop : Filter ℝ)} {N₁ : MovingProbes P₂ (atTop : Filter ℝ)}
    {R₁ : NeutralRing G₁ E₁ F₁ Y₁} {m₁ : E₁ →ₗ[ℂ] ℂ} {ξ u : ℂ}
    {X₁ K₁ : Type} [MeasurableSpace X₁] [TopologicalSpace X₁]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    {T₁ : SmoothPair X₁ K₁} {S₁ : MagneticScales} {ι₁ : Type} {ν : Filter ι₁} [ν.NeBot]
    {k₁ : ι₁ → (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) → ℂ}
    (A₁ : MagneticComparison R₁ M₁ N₁ m₁ ξ S₁ T₁ u ν k₁)
    (D₁ : NeutralData A₁.local_reading S P)

theorem magnetic_reading (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (k : ScalarIdentity F one) (hn : C.normalizedUnit one)
    (w : VacuumMatch C φ one S P D₁.a D₁.one) (fp : FinitePart) :
    let v := C.point φ Z₀.fields.vacuum Z₀.fields.vacuum
    v^2 = ξ ∧ v ≠ 0 ∧
      u = v^2 * (S₁.profiles T₁ : ℂ) ∧
      S₁.numerator T₁ / (S₁.upper * S₁.profiles T₁) ≤ (v^2).re ∧ (v^2).im = 0 := by
  intro v
  letI := w.space
  letI := w.prob
  let r := D₁.reference fp
  have hv : v^2 = ξ := physical_coefficient (P := Ψ) q same h k hn r.Φ w.pos w.embed
    w.ev w.z r.v r.one w.unit (w.charge r.v) r.scalar w.pair
  have nz : v ≠ 0 := fun eq => A₁.positive.ne' (hv.symm.trans (by rw [eq]; norm_num))
  rw [hv]
  exact ⟨rfl,nz,A₁.identify,A₁.lower⟩

#print axioms XuGap.EnergyUnits.magnetic_reading
end EnergyUnits
end XuGap
