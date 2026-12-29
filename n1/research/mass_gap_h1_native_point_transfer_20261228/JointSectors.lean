import D4Bridge.OrderedFloor
import XuGap.NativeSectorChiralSquare947

/-! An alternative verification of the scalar in a common direct integral. The Hilbert space of the central test need not equal a sector Hilbert space. This does not supply the local chiral identity. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {t₀ : ℝ} {g : ℕ → EquatorTime t₀}

variable {H Λ ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] [MeasurableSpace Λ]
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {J : Ξ → JointSpectrum H} {Z : ∀ x, ContinuumSector (J x) Λ ι}
    {F : ∀ x, PointMultiplet (Z x).fields.susy V τ} {C : ∀ x, MultipletChart (Z x) (F x)}
    {B : ∀ x, SpinKinematics (Z x).action} {R : ∀ x, PointLorentz (C x) (B x)}
    {Y : ∀ x, SpecialTensor (R x)} {s : Ξ → V}
    {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : AngleModes ρ G E} {O : Ξ → WilsonTable E V}
    {m : Ξ → ℕ} {K δ : Ξ → ℝ}

theorem squared_on_grid
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [IsFiniteMeasure ν] {ξ : ℂ} (pos : 0 < ξ.re)
    (ok : Ξ → Prop) (hok : ∀ᵐ x ∂ν, ok x)
    (v : Ξ → ℂ) (hv : AEMeasurable v ν) (M : ℝ)
    (hM : ∀ᵐ x ∂ν, ‖v x‖ ≤ M)
    (same : ∀ᵐ x ∂ν, (C x).mean (s x) = v x)
    (test Ω : H₀) (Φ qY : ℕ → H₀)
    (ring : Tendsto (fun n => Φ n - ξ • Ω - qY n) atTop (𝓝 0))
    (pair : ∀ᶠ n in atTop, ⟪test,Φ n⟫_ℂ =
      ∫ x, NativeSectorChiralSquare947.chiralTest v ξ x * v x^2 ∂ν)
    (vac : ⟪test,Ω⟫_ℂ = ∫ x, NativeSectorChiralSquare947.chiralTest v ξ x ∂ν)
    (kill : ∀ᶠ n in atTop, ⟪test,qY n⟫_ℂ = 0)
    (hg : DenseRange g)
    (hc : ∀ᵐ x ∂ν, ∀ j, ContinuousOn ((O x).c j) (Set.Ici t₀))
    (hd : ∀ᵐ x ∂ν, 0 < δ x)
    (h : ∀ i n, ∀ᵐ x ∂ν, atGridPoint (Y x) A (O x) (s x) (m x) (K x) (δ x) (g i) n) :
    ∀ᵐ x ∂ν, ok x ∧ ((C x).mean (s x))^2 = ξ ∧ (C x).mean (s x) ≠ 0 ∧
      sampledProducts (Y x) A (O x) (s x) := by
  have hs := NativeSectorChiralSquare947.actual_sector_square ν v ξ hv M hM
    test Ω Φ qY ring pair vac kill
  have hn := NativeSectorChiralSquare947.actual_sector_nonzero ν v ξ pos hs
  have hp := sectors_sampled hg hc hd h
  filter_upwards [hok,same,hs,hn,hp] with x hk hx hsq hnz hpr
  rw [hx]
  exact ⟨hk,hsq,hnz,hpr⟩

#print axioms XuGap.NativeSchwartz.squared_on_grid
end XuGap.NativeSchwartz
