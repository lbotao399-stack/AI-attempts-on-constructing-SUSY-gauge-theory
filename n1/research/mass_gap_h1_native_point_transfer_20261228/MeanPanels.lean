import D4Bridge.PeriodicParts

/-! For the sector comparison, separate the sum of the original mean span and the image of the common local coefficient space. Neither the measuring family nor the full field space needs to be finite. -/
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

def comparisonPanel (P₀ : Separated I V) (O : WilsonTable (AngularHilbert d) V)
    (s l : V) (L : E →ₗ[ℂ] V) :=
  sensors (meanSpan O s l ⊔ LinearMap.range L) P₀.eval

def sectorExpansion (P₀ : Separated I V) (A₀ : SiteData I V)
    (O : WilsonTable (AngularHilbert d) V) (s l : V)
    (L : E →ₗ[ℂ] V) (β : ℝ → ℂ) (u : G → ℝ → E) : Prop :=
  ∀ i ∈ comparisonPanel P₀ O s l L, ∀ g,
    Tendsto (fun t => siteAverage A₀ s i t - β t * P₀.eval i l -
      P₀.eval i (L (u g t))) atTop (𝓝 0)

theorem mean_identified (err : observedMoments Y s P₀ A₀ O)
    (w : ∑ g, a g = 1) (L : E →ₗ[ℂ] V) (hu : c.HasValue (rotationMean a u) z)
    (test : sectorExpansion P₀ A₀ O s l L β u) :
    O.collision c s - c.value β • l = L z := by
  let v := O.collision c s - c.value β • l
  have hv : v - L z ∈ meanSpan O s l ⊔ LinearMap.range L :=
    Submodule.mem_sup.mpr ⟨v,mean_span_sub O c s l (c.value β),-L z,
      Submodule.neg_mem _ ⟨z,rfl⟩,(sub_eq_add_neg _ _).symm⟩
  apply sub_eq_zero.mp
  apply P₀.detects
  simp only [map_zero]
  apply sensors_detect (L := P₀.eval) hv
  intro i hi
  have h : c.value (siteAverage A₀ s i - P₀.eval i l • β) = P₀.eval i (L z) :=
    rotation_reading w ((P₀.eval i).comp L) _ hu (by
      intro g
      simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm (P₀.eval i l),
        LinearMap.comp_apply] using test i hi g)
  rw [map_sub,map_smul,smul_eq_mul,site_part err,mul_comm (P₀.eval i l)] at h
  change P₀.eval i (O.collision c s - c.value β • l - L z) = 0
  rw [map_sub,map_sub,map_smul,smul_eq_mul,h,sub_self]

#print axioms XuGap.NativeSchwartz.comparisonPanel
#print axioms XuGap.NativeSchwartz.sectorExpansion
#print axioms XuGap.NativeSchwartz.mean_identified
end XuGap.NativeSchwartz
