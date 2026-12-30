import SelectedSector.Reconstruction
import SelectedSector.PointWilson

/-! Restrict the compact coefficient space by one linear restriction
on the constant angular mode of the ordered scalar entry. Every
permitted curve may diverge in the remaining coordinates. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
attribute [local instance] sphere_compact angularHilbert_finite
variable {d q k : ℕ} {W : TensorWindow B₀ q}
    {A : PointRotation (F.rightHook.q (spinUnit 1))}
variable {I : Type} {p : Separated I V} {out : Fin k → V}
    {M M' : Submodule ℂ (NativeCanonicalCoordinates d q k)}
    {L : SiteData I V}

theorem AngularTests.mono (h : AngularTests p L W out M) (e : M ≤ M') :
    AngularTests p L W out M' := by
  intro i x y m a c eq γ
  exact h i x y m a c (fun z ω => eq ⟨z.val,e z.property⟩ ω) γ

theorem AngularTests.raw (h : AngularTests p L W out M)
    (a : Interpolation (response p out M))
    (Y : SpecialTensor R) (s : V) (hW : CollisionSpace Y s (LinearMap.range W.restore)) :
    OrderedOPE Y (cartesianModes d)
      ((originalCoefficientTable out (coefficients a L W)).extend W.read) p L.angular s := by
  letI : IsProbabilityMeasure uniformAngle.μ := angularProbability_prob
  refine originalAngular_orderedFromRaw C Y s p L (cartesianModes d) (cartesianTable d)
    _ _ hW euclideanFlows_axes ?_
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ i
  obtain ⟨b,δ,hb,hδ,u⟩ := h.uniform a i x y
  exact ⟨b,δ,hb,hδ,u.mono fun _ ht => Eventually.of_forall ht⟩

theorem AngularTests.zero (h : AngularTests p L W out M)
    (Y : SpecialTensor R) (s : V) (hW : CollisionSpace Y s (LinearMap.range W.restore))
    (j : I)
    (hz : ∀ z : M, p.eval j (nativeCanonicalTensorRead out W.read (1,0) s s z.val) = 0) :
    Tendsto (uniformAngle.meanTest L.angular s () j) atTop (𝓝 0) := by
  obtain ⟨a⟩ := interpolation_exists (response p out M)
  let O := (originalCoefficientTable out (coefficients a L W)).extend W.read
  have e (t : ℝ) : p.eval j (O.value s s (1,0) t) = 0 := by
    unfold O
    rw [←nativeCanonicalSlotTensor_read]
    exact hz (sampled a L W t)
  have u := (h.raw a Y s hW).average.rem () j
  refine u.congr' (Eventually.of_forall fun t => ?_)
  change _ - ∑ i, O.c i t • p.eval j (O.op i (1,0) s s) = _
  have he := e t
  rw [WilsonTable.value,map_sum] at he
  simp_rw [map_smul] at he
  rw [he,sub_zero]

#print axioms XuGap.SelectedSector.AngularTests.mono
#print axioms XuGap.SelectedSector.AngularTests.raw
#print axioms XuGap.SelectedSector.AngularTests.zero
end XuGap.SelectedSector
