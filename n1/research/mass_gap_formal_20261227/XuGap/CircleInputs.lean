import XuGap.RayInputs

/-!
# The primary circle from joint continuum inputs

The initial equality, polynomial approximants, intermediate-energy
bounds on products and all strict transfer estimates are conclusions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}
variable {Ω A B I : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
  {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart} {n m : ℕ} {z : WeylPair}
variable {w₀ : Momentum} {v₀ : ℂ} {S₀ : ℝ}

structure CircleInputs (C : MultipletChart Z F) (v₀ : ℂ) (w₀ : Momentum)
    (K : UnitGradient D S P (H →L[ℂ] H)) (L : FinitePart) where
  x : Spatial
  nonzero : x ≠ 0
  vector : spaceVector x = (1/2:ℝ) • w₀
  s : V
  f : V
  scalar : SingleParity F false f
  centered : C.Centered s f v₀
  n : ℕ
  along : ∀ y, WilsonAlong J n (K.ray y) (C.logN x s (F.oneForm (spaceVector x) y))
  inputs : ∀ u, spinRay u 0 = 1 → ⟪w₀,spinRay u⟫_ℝ = 0 →
    ∃ z b, spinRay (conj z) 0 = 1 ∧
      MovingSite F x u z s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b ∧
      MovingSite F x u z f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b ∧
      Nonempty (LineFrame C x u f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b) ∧
      RayInputsAvailable C x s b u z K L

def CircleInputs.physical (h : CircleInputs C v₀ w₀ K L) : PhysicalCircle C v₀ w₀ where
  x := h.x
  nonzero := h.nonzero
  vector := h.vector
  s := h.s
  f := h.f
  scalar := h.scalar
  centered := h.centered
  K := K.physical C L h.n
  data u hu hw := by
    obtain ⟨z,b,hz,r,a,t,k⟩ := h.inputs u hu hw
    exact ⟨z,b,hz,a,t,k.realize h.nonzero r (h.along _)⟩

theorem CircleInputs.primary (T : CapLift Z.action) (h : CircleInputs C v₀ w₀ K L) :
    Z.shell.RootedGradient S₀ C.primary v₀ w₀ :=
  h.physical.rooted T

#print axioms XuGap.CircleInputs.primary

end XuGap
