import BufferGap
import XuGap.ContinuumGap

/-!
# Uniform connected Euclidean correlations in the conditional H1 sector

This client reuses exactly the chart, field data, and twenty explicit inputs of
the continuum implication. The two vectors may be chosen after the cutoff.
-/
noncomputable section
open scoped InnerProductSpace
namespace XuGap

theorem JointSpectrum.connected_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : JointSpectrum H) {e : ℝ} (flat : S.cut e = S.cut 0)
    (Ω : H) (vac : ∀ w, S.cut 0 w = ⟪Ω,w⟫_ℂ • Ω) (n : ℕ) (v w : H) :
    ‖⟪v,(S.buffer ^ (n+1)) w⟫_ℂ - ⟪Ω,w⟫_ℂ * ⟪v,Ω⟫_ℂ‖ ≤
      ‖v‖ * (Real.exp (-e) ^ (n+1) * ‖w‖) := by
  rw [← inner_smul_right, ← vac, ← inner_sub_right, ← ContinuousLinearMap.sub_apply]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((S.buffer ^ (n+1) - S.cut 0).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (S.buffer_iterates flat n) (norm_nonneg _))) (norm_nonneg _))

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

theorem MultipletChart.gap_and_euclidean_decay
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
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      (∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2)) ∧
      J.cut e = J.cut 0 ∧ ‖J.buffer - J.cut 0‖ < 1 ∧
      (∀ n : ℕ, ‖J.buffer ^ (n+1) - J.cut 0‖ ≤ Real.exp (-e) ^ (n+1)) ∧
      ∀ (n : ℕ) (v w : H),
        ‖⟪v,(J.buffer ^ (n+1)) w⟫_ℂ -
          ⟪(Z.fields.vacuum : H),w⟫_ℂ * ⟪v,(Z.fields.vacuum : H)⟫_ℂ‖ ≤
          ‖v‖ * (Real.exp (-e) ^ (n+1) * ‖w‖) := by
  obtain ⟨e,he,ground,susy,hp,proj,ran,spec⟩ :=
    MultipletChart.gap_from_continuum D a k kt names N hM ht hk ha norm E₀ T₀ L spaces
      full cov X err surface
  have flat : J.cut e = J.cut 0 := by
    ext v
    exact J.cut_kernel he.le v (by rw [hp];rfl)
  have vac := proj
  rw [flat] at vac
  exact ⟨e,he,ground,susy,hp,proj,ran,spec,flat,J.gap_iff_buffer.mp ⟨e,he,flat⟩,
    J.buffer_iterates flat,J.connected_bound flat _ vac⟩

#print axioms XuGap.JointSpectrum.connected_bound
#print axioms XuGap.MultipletChart.gap_and_euclidean_decay
end XuGap
