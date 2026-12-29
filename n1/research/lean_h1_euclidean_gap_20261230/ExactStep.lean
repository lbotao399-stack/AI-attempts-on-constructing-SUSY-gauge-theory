import ExactRate
import SectorDecay

/-!
# Exact one-step bound, word readings and the original H1 terminal

At a given rate a non-strict norm bound is correct. It does not
force a flat closed projection at that same endpoint.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (Z : ContinuumSector S L ι)

theorem ContinuumSector.word_iff_step {e : ℝ} (he : 0 < e) :
    Z.wordDecay e ↔ ‖S.buffer - S.cut 0‖ ≤ Real.exp (-e) := by
  constructor
  · intro h
    have lim : Tendsto (fun d : ℝ => Real.exp (-d)) (𝓝[<] e) (𝓝 (Real.exp (-e))) :=
      (show Continuous (fun d : ℝ => Real.exp (-d)) by fun_prop).continuousWithinAt
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT he] with d hd
    exact S.buffer_of_flat_cut (Z.flat_of_wordDecay hd.1.le hd.2 h)
  intro h
  apply (Z.word_iff_mass he).mpr
  intro p hp
  by_cases h0 : p = 0
  · exact Or.inl h0
  right
  have lim : Tendsto (fun d : ℝ => d^2) (𝓝[<] e) (𝓝 (e^2)) :=
    (continuous_id.pow 2).continuousWithinAt
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT he] with d hd
  obtain ⟨a,hda,hae⟩ := exists_between hd.2
  have ha := hd.1.trans hda
  have flat := S.flat_cut_of_buffer ha.le
    (h.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hae)))
  have hw := Z.word_read.mpr (S.denseRead_of_flat flat _)
  exact (((Z.mass_of_wordDecay hd.1 hda hw).2.2.2.2.2 p hp).resolve_left h0).2

end XuGap

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {Y : SpecialTensor R} {s : V}
variable {l : V} {c : FinitePart}
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
variable {U : SpinStress V} {κ : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V}

theorem MultipletChart.word_readout_from_continuum
    (D : TensorLaw P B₀) (a : TensorWard F B₀)
    (k : C.realTests) (kt : C.allTests) (names : C.exhausts) (N : AmbientNet Z.fields)
    (hM : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (norm : StressNormalization C U)
    (E₀ : SmoothSpectators C I) (T₀ : SeparatedTests P (E₀.separated P k kt) A₀)
    (L : ExteriorTurns R B₀ (E₀.separated P k kt) A₀) (spaces : (L.orbit D A).testSpaces)
    (full : A.contains Y s) (cov : EuclideanRows P A T)
    (X : WilsonIdentity R (T.table.extend A.read) c s l)
    (err : CollisionList Y s (A.poleEstimate R (E₀.separated P k kt) A₀ T))
    (surface : SurfaceRemainders Y (cartesianModes d) (T.table.extend A.read) s) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧ J.cut e = J.cut 0 ∧ Z.wordDecay e ∧
      ‖J.buffer - J.cut 0‖ ≤ Real.exp (-e) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  obtain ⟨e,he,_,_,hp,_,_,_,flat,_⟩ :=
    MultipletChart.gap_and_euclidean_decay D a k kt names N hM ht hk ha norm E₀ T₀ L spaces
      full cov X err surface
  have hw := Z.word_read.mpr (J.denseRead_of_flat flat _)
  exact ⟨e,he,hp,flat,hw,(Z.word_iff_step he).mp hw,(Z.word_iff_mass he).mp hw⟩

#print axioms XuGap.ContinuumSector.word_iff_step
#print axioms XuGap.MultipletChart.word_readout_from_continuum
end XuGap
