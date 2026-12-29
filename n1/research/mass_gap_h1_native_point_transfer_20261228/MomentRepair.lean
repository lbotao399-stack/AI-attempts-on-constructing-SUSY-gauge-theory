import D4Bridge.RowPrediction

/-! A single correction preserves both the displaced and the undisplaced angular tests with their original spectators. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped InnerProductSpace ComplexConjugate ENNReal Classical


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {B₀ : TensorBasis V} {R : PointLorentz C B}
    {P : PointParity R} {Y : SpecialTensor R}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
open scoped TensorProduct
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}

attribute [local instance] poleAngles_compact
variable {T' : PolynomialRows V d m} {L : V →ₗ[ℂ] SlotSpace m}

theorem reverse_moment (x y : AngleTest) :
    uniformAngle.moment x y = uniformAngle.moment y x := by
  apply integral_congr_ae
  filter_upwards with ω
  rw [mul_comm]

theorem moment_repair (h : smallChange T T') (b : Bool) (i : I)
    (P₀ : Separated I V) (A₀ : SiteData I V) (L : V →ₗ[ℂ] SlotSpace m)
    (v w : V) (z : AngleTest)
    (hz : z ∈ uniformAngle.smallTests
      ((T.table.extend L).angularError (cartesianModes d) P₀ A₀ v w i) (SiteData.rate b)) :
    z ∈ uniformAngle.smallTests
      ((T'.table.extend L).angularError (cartesianModes d) P₀ A₀ v w i) (SiteData.rate b) := by
  let g := fun t => (T.table.extend L).prediction (cartesianModes d) P₀ v w i t -
    (T'.table.extend L).prediction (cartesianModes d) P₀ v w i t
  have h₁ : (fun t => uniformAngle.moment z (g t)) ∈ decayingSpan ℂ :=
    decaying_map (prediction_change h L P₀ i v w) (uniformAngle.moment z)
  have h₂ : Tendsto (fun t => SiteData.rate b t * uniformAngle.moment z (g t))
      atTop (𝓝 0) := by
    cases b
    · simpa [SiteData.rate] using decaying_zero h₁
    exact decaying_zero (decaying_radius h₁)
  let e (Q : PolynomialRows V d m) := (Q.table.extend L).angularError
    (cartesianModes d) P₀ A₀ v w i
  change Tendsto (fun t => SiteData.rate b t * uniformAngle.moment (e T t) z) atTop (𝓝 0) at hz
  change Tendsto (fun t => SiteData.rate b t * uniformAngle.moment (e T' t) z) atTop (𝓝 0)
  have q := hz.add h₂
  rw [add_zero] at q
  refine q.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mul_add,reverse_moment (e T t),reverse_moment (e T' t),← map_add]
  have r : e T t + g t = e T' t := by
    unfold e g WilsonTable.angularError
    abel
  rw [r]

theorem measurements_after_repair (h : smallChange T T')
    (err : sampleMeasurements Y s P₀ A₀ L T) :
    sampleMeasurements Y s P₀ A₀ L T' := by
  intro b p hp
  have hw := (measurement_iff (b := b) (v := p.1) (w := p.2) (L := L)
    (T := T) (P₀ := P₀) (A₀ := A₀)).mpr (err b p hp)
  apply (measurement_iff (b := b) (v := p.1) (w := p.2) (L := L)
    (T := T') (P₀ := P₀) (A₀ := A₀)).mp
  apply finite_moments_iff.mpr
  intro i a ha
  exact moment_repair h b i P₀ A₀ L p.1 p.2 _ (finite_moments_iff.mp hw i a ha)

#print axioms XuGap.NativeSchwartz.reverse_moment
#print axioms XuGap.NativeSchwartz.moment_repair
#print axioms XuGap.NativeSchwartz.measurements_after_repair
end XuGap.NativeSchwartz
