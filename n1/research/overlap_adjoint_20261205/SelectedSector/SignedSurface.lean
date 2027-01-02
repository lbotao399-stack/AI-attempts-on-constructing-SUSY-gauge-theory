import SelectedSector.PrimitiveDirection
import SelectedSector.FiniteTail
import XuGap.SurfaceRemainders

/-! One common angular table, including its original subtraction.
Only the three signed combinations enter the energy estimates. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J : Current Q bar s)
variable {α : Type} {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : AngleModes ρ G E) (O : WilsonTable E W)
    (X : SpinSlots 1 5 →ₗ[ℂ] W)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (F : ContinuumFields S.resolution (Bool × W))

def EnergyTests (F : ContinuumFields S.resolution (Bool × W)) :=
  Spatial → Lists F → EnergyPair.Probes S → (ℝ → W) → Prop

structure SignedSurface (F : ContinuumFields S.resolution (Bool × W))
    (J : Current Q bar s) (X : SpinSlots 1 5 →ₗ[ℂ] W) (A : AngleModes ρ G E)
    (O : WilsonTable E W) (b : EnergyTests F) : Prop where
  local_c : O.integrable
  gradient : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ i : Fin 2,
    let x := halfSite ω
    let v := J.form (spaceVector x) (spinUnit i)
    b x (gradientList F x s v) (gradientProbe F x s v) (O.gradientAt A ω s v)
  current : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    let x := halfSite ω
    let a := J.ray u
    b x (currentList F x s a) (currentProbe F x s a) (O.rayValue A ω s a)
  curl : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    let x := halfSite ω
    let a := J.ray u
    let v := J.form (spaceVector x) (conj u)
    let w := J.primitive X u x
    b x (curlList F x s a v w) (curlProbe F x s a v w) (O.curlAt A ω s a v w)

def commonTests (F : ContinuumFields S.resolution (Bool × W)) : EnergyTests F :=
  fun x _ u w => CommonEstimate F x u w

variable {F J A O X}

theorem SignedSurface.change {b b' : EnergyTests F} (h : SignedSurface F J X A O b)
    (v : ∀ x q u w, represents F q u → b x q u w → b' x q u w) :
    SignedSurface F J X A O b' where
  local_c := h.local_c
  gradient ω hw i := v _ _ _ _ (gradientList.exact F _ _ _) (h.gradient ω hw i)
  current ω hw u hu hp := v _ _ _ _ (currentList.exact F _ _ _) (h.current ω hw u hu hp)
  curl ω hw u hu hp := v _ _ _ _ (curlList.exact F _ _ _ _ _) (h.curl ω hw u hu hp)

#print axioms XuGap.SelectedSector.EnergyTests
#print axioms XuGap.SelectedSector.SignedSurface
#print axioms XuGap.SelectedSector.commonTests
#print axioms XuGap.SelectedSector.SignedSurface.change
end XuGap.SelectedSector
