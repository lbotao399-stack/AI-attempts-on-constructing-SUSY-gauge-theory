import D4Bridge.GridRoster

/-! Select common sectors by intersecting only the countable observations. The constants may depend on the sector, but are fixed before selecting observations. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {t₀ : ℝ} {g : ℕ → EquatorTime t₀}

theorem sectors_closed (hg : DenseRange g) {p : Ξ → EquatorTime t₀ → ℕ → Prop}
    (hc : ∀ᵐ x ∂ν, ∀ n, IsClosed {u | p x u n})
    (h : ∀ i n, ∀ᵐ x ∂ν, p x (g i) n) : ∀ᵐ x ∂ν, ∀ u n, p x u n := by
  have he : ∀ᵐ x ∂ν, ∀ i n, p x (g i) n :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)
  filter_upwards [hc,he] with x hx ht
  exact fun u n => hg.induction_on u (hx n) fun i => ht i n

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

theorem sectors_sampled (hg : DenseRange g)
    (hc : ∀ᵐ x ∂ν, ∀ j, ContinuousOn ((O x).c j) (Set.Ici t₀))
    (hd : ∀ᵐ x ∂ν, 0 < δ x)
    (h : ∀ i n, ∀ᵐ x ∂ν, atGridPoint (Y x) A (O x) (s x) (m x) (K x) (δ x) (g i) n) :
    ∀ᵐ x ∂ν, sampledProducts (Y x) A (O x) (s x) := by
  have he := sectors_closed (ν := ν) (p := fun x =>
    atGridPoint (Y x) A (O x) (s x) (m x) (K x) (δ x)) hg
    (hc.mono fun _ hx n => roster_closed hx n) h
  filter_upwards [hc,hd,he] with x hx dx bx
  exact grid_to_products hg hx dx (grid_iff_tests.mpr fun i => bx (g i))

#print axioms XuGap.NativeSchwartz.sectors_closed
#print axioms XuGap.NativeSchwartz.sectors_sampled
end XuGap.NativeSchwartz
