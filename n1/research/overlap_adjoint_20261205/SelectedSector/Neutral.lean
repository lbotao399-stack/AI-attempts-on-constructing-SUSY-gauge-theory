import SelectedSector.Incidence
import SelectedSector.ScalarShell

/-! Physical scalar and spin-one data before taking subspace limits.
All maps at one level use the same coordinates. A common upper bound
on the three errors may be obtained by taking their maximum. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

open XuGap.NativeRingNeutralRank947
variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [AddCommGroup Y] [Module ℂ Y]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] F} {neutral : Submodule ℂ E}
variable {H V U : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U]

structure Neutral (b : Y →ₗ[ℂ] E) (q : E →ₗ[ℂ] F) (neutral : Submodule ℂ E) (H V U : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [NormedAddCommGroup U] [NormedSpace ℂ U] where
  square : q.comp b = 0
  T : ℕ → neutral →ₗ[ℂ] H
  inj : ∀ n, Function.Injective (T n)
  K : ℕ → Submodule ℂ V
  rank : ∀ n, Module.finrank ℂ (K n) = 2
  coord : V →ₗ[ℂ] (Fin 3 → ℂ)
  distinct : Function.Injective coord
  B₀ : Submodule ℂ H
  S₂ : H
  charge : H →L[ℂ] U
  free : LinearMap.ker charge.toLinearMap = B₀ ⊔ ℂ ∙ S₂
  linear : (Fin 3 → ℂ) →ₗ[ℂ] H
  value : linear pureU = (-6:ℂ) • S₂
  incoming : ∀ x ∈ B₀, ∃ y : ℕ → neutral.comap b,
    Tendsto (fun n => T n (scalarImage b neutral (y n))) atTop (𝓝 x)
  F : ℕ → H →L[ℂ] U
  C : ℕ → V →L[ℂ] ℂ
  L : ℕ → V →L[ℂ] H
  cubic : V →L[ℂ] ℂ
  coeff : ∀ v, cubic v = (-4:ℂ) * coord v 1
  line : V →L[ℂ] H
  read : ∀ v, line v = linear (coord v)
  f : Tendsto F atTop (𝓝 charge)
  c : Tendsto C atTop (𝓝 cubic)
  l : Tendsto L atTop (𝓝 line)
  r : ℕ → ℝ
  small : Tendsto r atTop (𝓝 0)
  outgoing : ∀ᶠ n in atTop, ∀ x ∈ (LinearMap.ker (q.comp neutral.subtype)).map (T n),
    ‖F n x‖ ≤ r n * ‖x‖
  forbidden : ∀ᶠ n in atTop, ∀ v ∈ K n, ‖C n v‖ ≤ r n * ‖v‖
  hit : ∀ᶠ n in atTop, ∀ v ∈ K n, ∃ y ∈ (LinearMap.range (scalarImage b neutral)).map (T n),
    ‖y - L n v‖ ≤ r n * ‖v‖

variable (D : Neutral b q neutral H V U)

def Neutral.B (n : ℕ) := (LinearMap.range (scalarImage b neutral)).map (D.T n)
def Neutral.Z (n : ℕ) := (LinearMap.ker (q.comp neutral.subtype)).map (D.T n)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ H] [FiniteDimensional ℂ V] in
theorem Neutral.incl (n : ℕ) : D.B n ≤ D.Z n := by
  apply Submodule.map_mono
  rintro _ ⟨y,rfl⟩
  exact LinearMap.congr_fun D.square (y:Y)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem Neutral.injected {φ : ℕ → ℕ} (hφ : StrictMono φ) (B : PlaneLimit (D.B ∘ φ)) :
    D.B₀ ≤ B.space := by
  intro x hx
  obtain ⟨y,e⟩ := D.incoming x hx
  exact B.contains (fun n => ⟨_,⟨y (φ n),rfl⟩,rfl⟩) (e.comp hφ.tendsto_atTop)

#print axioms XuGap.SelectedSector.Neutral
#print axioms XuGap.SelectedSector.Neutral.B
#print axioms XuGap.SelectedSector.Neutral.Z
#print axioms XuGap.SelectedSector.Neutral.incl
#print axioms XuGap.SelectedSector.Neutral.injected
end XuGap.SelectedSector
