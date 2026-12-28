import XuGap.ChiralProduct

/-!
# From angular and radial words to one circle-wide gradient

The angular evaluation point is the spatial separation on the
Euclidean unit sphere. The radial expansion uses one energy order
and one linear action before selecting a polarization.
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) {D : LeftCasimir P W}
variable (A : DottedContent D)
variable {I : Type} {P₀ : Separated I V} {Φ : AngularWord P₀ Unit} {L : FinitePart}
    {a₀ : MeanWard F u Φ}
variable (X : ChiralProduct P W s l Φ L)

abbrev UnitSphere₃ := {w : Momentum // ‖w‖ = 1}

variable {E₁ E₂ : Type}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  {Δ : AngularExpansion UnitSphere₃ E₁ E₂} {ω : UnitSphere₃}

structure GradientOPE (C : MultipletChart Z F) (s : V) (x : Spatial)
    (P₀ : Separated I V) (E₂ : Type) where
  N : AngularWord P₀ (E₂ × WeylPair)
  matrix : E₂ → I → ℝ → WeylPair →ₗ[ℂ] ℂ
  test : ∀ b i z, N.test (b,z) i =ᶠ[atTop] fun t => matrix b i t z
  order : ℕ
  ray : WeylPair → WilsonWord (H →L[ℂ] H)
  lin : ℝ → WeylPair →ₗ[ℂ] H →L[ℂ] H
  hlin : ∀ z t, 0 ≤ t → (ray z).field t = lin t z
  along : ∀ z, WilsonAlong J order (ray z) (C.logN x s (F.oneForm (spaceVector x) z))

variable (G : GradientOPE C s x P₀ E₂)

def GradientOPE.data (Δ : AngularExpansion UnitSphere₃ E₁ E₂) (ω : UnitSphere₃) :
    UnitGradient Δ (A.spin h) P₀ (H →L[ℂ] H) where
  w := ω
  v := X.Y
  i := C.onCut 1
  N := G.N
  L := G.matrix
  hL := G.test
  ray := G.ray
  lin := G.lin
  hlin := G.hlin

def GradientOPE.gradient (Δ : AngularExpansion UnitSphere₃ E₁ E₂) (ω : UnitSphere₃) :
    WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H :=
  (G.data h A X Δ ω).physical C L G.order

theorem GradientOPE.gradient_apply (Δ : AngularExpansion UnitSphere₃ E₁ E₂)
    (ω : UnitSphere₃) (d : WeylPair) (c : ℝ) :
    G.gradient h A X Δ ω d c =
      C.full ((A.spin h).fundamental X.Y d + (G.data h A X Δ ω).angular L d) c +
        J.restore G.order ((G.ray d).integrated L) c := rfl

#print axioms XuGap.GradientOPE.gradient_apply

end XuGap
