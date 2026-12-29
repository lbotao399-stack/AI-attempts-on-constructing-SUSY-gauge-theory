import D4Bridge.DenseProducts

/-! All samples at one grid point share the same energy order, cost and exponent. The integer cut is quantified outside the sample list. -/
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

variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : AngleModes ρ G E} {O : WilsonTable E V} {ω : UnitSphere₃}
variable {t₀ : ℝ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} {Y : SpecialTensor R}
    {g : ℕ → EquatorTime t₀} {m : ℕ} {K δ : ℝ}

def atGridPoint (Y : SpecialTensor R) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (s : V) (m : ℕ) (K δ : ℝ)
    (p : EquatorTime t₀) (n : ℕ) : Prop :=
  ∀ b, ∀ z ∈ collisionSamples Y s b, cornerEstimate C A O b z.1 z.2 m K δ p n

def gridReadings (Y : SpecialTensor R) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (s : V) (m : ℕ) (K δ : ℝ) (g : ℕ → EquatorTime t₀) : Prop :=
  ∀ i b, ∀ z ∈ collisionSamples Y s b, productTest C A O b z.1 z.2 m K δ (g i)

theorem grid_iff_tests : gridReadings Y A O s m K δ g ↔
    ∀ i n, atGridPoint Y A O s m K δ (g i) n :=
  ⟨fun h i n b z hz => (product_iff_corners _).mp (h i b z hz) n,
    fun h i b z hz => (product_iff_corners _).mpr fun n => h i n b z hz⟩

variable [FiniteDimensional ℂ E]

theorem grid_to_products (hg : DenseRange g)
    (hc : ∀ j, ContinuousOn (O.c j) (Set.Ici t₀)) (hδ : 0 < δ)
    (h : gridReadings Y A O s m K δ g) : sampledProducts Y A O s := by
  intro ω hω b z hz
  exact ⟨m,K,δ,hδ,energy_from_grid hg hc (fun i => h i b z hz) hω⟩

theorem roster_closed (hc : ∀ j, ContinuousOn (O.c j) (Set.Ici t₀)) (n : ℕ) :
    IsClosed {p : EquatorTime t₀ | atGridPoint Y A O s m K δ p n} := by
  have ht : Continuous (fun x : EquatorTime t₀ => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  simp only [atGridPoint,Set.setOf_forall]
  apply isClosed_iInter
  intro b
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro _
  exact isClosed_le (continuous_ordered C A hc b z.1 z.2 m n).norm
    (continuous_const.mul (continuous_const.mul ht).rexp)

#print axioms XuGap.NativeSchwartz.atGridPoint
#print axioms XuGap.NativeSchwartz.gridReadings
#print axioms XuGap.NativeSchwartz.grid_iff_tests
#print axioms XuGap.NativeSchwartz.grid_to_products
#print axioms XuGap.NativeSchwartz.roster_closed
end XuGap.NativeSchwartz
