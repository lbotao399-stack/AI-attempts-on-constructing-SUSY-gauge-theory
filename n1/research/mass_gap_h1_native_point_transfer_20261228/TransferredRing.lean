import D4Bridge.MeanPanels

/-! A common scalar and the same finite-dimensional rotated coefficient on the two sides yield the sector chiral relation for every finite part. The map to the sector need only carry charge images to charge images. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V} {c : FinitePart} {ξ : ℂ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} {Y : SpecialTensor R} {d : ℕ}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
attribute [local instance] mean_finite
variable {O : WilsonTable (AngularHilbert d) V}


variable {G E X : Type} [Fintype G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup X] [Module ℂ X]
    {a : G → ℂ} {u : G → ℝ → E} {z : E} {β : ℝ → ℂ}

theorem transferred_ring
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    (act : G → E →ₗ[ℂ] E) (w : ∑ g, a g = 1) (neutral : Submodule ℂ E)
    (b : X →ₗ[ℂ] E) (q : E →ₗ[ℂ] T) (m : E →ₗ[ℂ] ℂ) (D : ℝ → E)
    (hN : ∀ x, (∑ g, a g • act g x) ∈ neutral)
    (ex : ∀ x ∈ neutral, q x = 0 → ∃ y, b y = x)
    (kill : ∀ y, m (b y) = 0)
    (hr : ∀ g, Tendsto (fun t => u g t - act g (D t)) atTop (𝓝 0))
    (hq : ∀ g, Tendsto (fun t => q (act g (D t))) atTop (𝓝 0))
    (periodic : ∀ g, Tendsto (fun t => ξ - β t - m (u g t)) atTop (𝓝 0))
    (L : E →ₗ[ℂ] V)
    (intertwine : ∀ y, L (b y) ∈ LinearMap.range (F.rightHook.q (spinUnit 1)))
    (test : sectorExpansion P₀ A₀ O s l L β u)
    (err : observedMoments Y s P₀ A₀ O) :
    Tendsto β atTop (𝓝 ξ) ∧ ∀ f : FinitePart, ringReading F P₀ A₀ f s l ξ := by
  have parts := ward_parts act a neutral b q D u hN ex hr hq
  have lim := periodic_limit w m b kill parts periodic
  refine ⟨lim,fun f => (ring_reading_iff err f l ξ).mpr ?_⟩
  obtain ⟨y,hy⟩ := parts f
  have e := mean_identified err w L hy test
  rw [f.limit lim] at e
  rw [e]
  exact intertwine y

#print axioms XuGap.NativeSchwartz.transferred_ring
end XuGap.NativeSchwartz
