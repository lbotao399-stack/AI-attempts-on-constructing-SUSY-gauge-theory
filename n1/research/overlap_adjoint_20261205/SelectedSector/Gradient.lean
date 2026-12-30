import SelectedSector.Reference
import XuGap.TensorCollisionRay

/-! Raw angular and Wilson data before inserting the primitive.
The same source fixes both columns, the auxiliary angular terms
and the chosen coefficient of the unit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 680000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable {N : Laws J Z.fields} {O : Orbit J M B}
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP} {R : Extraction}
variable {I : Labels b q bar}
variable {Ω E₀ E₁ T : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    {τ : ℕ → ℝ} {hτ : Tendsto τ atTop atTop}

structure Radial (N : Laws J Z.fields) (O : Orbit J M B) (P : Periodic A ξ ξP)
    (R : Extraction) (I : Labels b q bar) (τ : ℕ → ℝ)
    (Ω E₀ E₁ T : Type) [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] where
  space : AngularExpansion Ω E₀ E₁
  spin : DottedSpin (N.Space Z) WeylPair
  p : Separated T (N.Space Z)
  w : Ω
  i : N.Space Z →ₗ[ℂ] (H →L[ℂ] H)
  first : AngularWord p (E₁ × WeylPair)
  pairing : E₁ → T → ℝ → WeylPair →ₗ[ℂ] ℂ
  agrees : ∀ b j z, first.test (b,z) j =ᶠ[atTop] fun t => pairing b j t z
  ray : WeylPair → WilsonWord (H →L[ℂ] H)
  lin : ℝ → WeylPair →ₗ[ℂ] (H →L[ℂ] H)
  linear : ∀ z t, 0 ≤ t → (ray z).field t = lin t z
  Φ : AngularWord p Unit
  U : MeanExpansion (O.multiplet N) p
  slots : Slots N O P R I spin
  matched : Matching N P I τ Φ

variable (X : Radial N O P R I τ Ω E₀ E₁ T)

def Radial.gradient : UnitGradient X.space X.spin X.p (H →L[ℂ] H) where
  w := X.w
  v := P.preimage N R I O
  i := X.i
  N := X.first
  L := X.pairing
  hL := X.agrees
  ray := X.ray
  lin := X.lin
  hlin := X.linear

def Radial.collision (hτ : Tendsto τ atTop atTop) (h : NeutralAction M I neutral)
    {v : ℂ} (e : v^2 = ξ) :
    CommonCollision (O.multiplet N) X.gradient (R.part τ hτ) (N.unit Z) v where
  Φ := X.Φ
  U := X.U
  decomposition := X.slots.decompose h
  scalar := X.matched.value X.slots h hτ e
  target := X.slots.target h

theorem Radial.relation (hτ : Tendsto τ atTop atTop) (h : NeutralAction M I neutral) :
    X.Φ.part (R.part τ hτ) () - ξ • N.unit Z = X.spin.q X.gradient.v :=
  X.matched.relation X.slots h hτ

theorem Radial.registered (hτ : Tendsto τ atTop atTop) (h : NeutralAction M I neutral) :
    N.equiv Z (X.Φ.part (R.part τ hτ) ()) =
      I.now (P.coefficient R) + ξ • J.π false J.one := by
  have he := X.matched.relation X.slots h hτ
  rw [X.slots.applied h,sub_eq_iff_eq_add] at he
  rw [he,map_add,map_smul,N.unit_read,Periodic.mean,LinearEquiv.apply_symm_apply]

#print axioms XuGap.SelectedSector.Radial
#print axioms XuGap.SelectedSector.Radial.gradient
#print axioms XuGap.SelectedSector.Radial.collision
#print axioms XuGap.SelectedSector.Radial.relation
#print axioms XuGap.SelectedSector.Radial.registered
end XuGap.SelectedSector
