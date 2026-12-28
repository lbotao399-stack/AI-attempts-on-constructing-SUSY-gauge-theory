import LocalBounds.WilsonPair
/-! Assemble the angular derivative and the radial word from basis
measurements. All point fields continue to be read in the given band. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {n : Spatial} {j : ℝ} {p : Bool}

variable {Ω E₀ E₁ I W U J : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {D₀ : AngularExpansion Ω E₀ E₁} {P : Separated I V} {S : DottedSpin V Z}
    {K : UnitGradient D₀ S P (Op H)} {fp : FinitePart}
    {R₀ : RotationFields V} {β : PointBoost R₀.q}
    {A' : RotationTests U} {φ : U →ₗ[ℂ] V →ₗ[ℂ] W}
    {shell : RotationShell R₀ A' φ J} {d : DottedFrame S z R₀.q}


def Compose.angularBasis (N : AngularWord P (E₁ × Z)) : Prop :=
  ∀ b j z, N.test (b,z) j =ᶠ[atTop] fun t =>
    z.1 * N.test (b,UniformGradient.north) j t + z.2 * N.test (b,UniformGradient.south) j t

theorem Compose.gradient_basis (K : UnitGradient D₀ S P (Op H)) : angularBasis K.N := by
  intro b j z
  filter_upwards [K.hL b j z,K.hL b j UniformGradient.north,K.hL b j UniformGradient.south]
    with t h hn hs
  rw [h,hn,hs]
  have eq : z = z.1 • UniformGradient.north + z.2 • UniformGradient.south := by
    ext <;> simp [UniformGradient.north,UniformGradient.south]
  exact (congrArg (K.L b j t) eq).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])

def Compose.gradientFromPair (D₀ : AngularExpansion Ω E₀ E₁) (S : DottedSpin V Z)
    (w₀ : Ω) (v₀ : V) (i : V →ₗ[ℂ] Op H) {N : AngularWord P (E₁ × Z)}
    (hN : angularBasis N) (X Y : WilsonWord (Op H)) : UnitGradient D₀ S P (Op H) where
  w := w₀
  v := v₀
  i := i
  N := N
  L b j t := spinLinear (N.test (b,UniformGradient.north) j t)
    (N.test (b,UniformGradient.south) j t)
  hL := hN
  ray := wilsonPair X Y
  lin t := spinLinear (X.field t) (Y.field t)
  hlin z t _ := wilson_pair_field X Y z t

#print axioms XuGap.Compose.gradient_basis
end XuGap
