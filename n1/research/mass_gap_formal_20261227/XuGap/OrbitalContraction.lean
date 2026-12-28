import XuGap.CartesianSlot

/-!
# Contracting a physical vector index with the transformed angular test

The matrix row acting on the test is the same row as the position
entry of the moving vector argument. This leaves a scalar contraction.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {u z : WeylPair} {s l v w a b : V} {t : ℝ}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
attribute [local instance] sphere_compact
variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [Fintype α]
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (p₀ : ProbeWard P P₀ L) (hu : spinRay u 0 = 1)
variable (O : WilsonTable E V)
variable {A O Y} (d : OrderedOPE Y A O P₀ L s)
variable (tr : AngularTranslation ρ G F L)
variable {W : PointRotation (F.rightHook.q (spinUnit 1))}
    {K : OrbitalLift A B} {D : LeftCasimir P W} {r : RestAxes B u}
    {j : Fin O.n} {g : Λ} {b₀ c₀ : ℂ} {ξ : Momentum → V}
variable (H₀ : WilsonAction P W K O) (hs : ∀ g, R.act g s = s)
    (hl : ∀ g, R.act g l = l)
variable (K) (r) (hx : AxisExpansion ξ)
    (hξ : ∀ y, R.act (r.returnBoost t) (ξ y) =
      b₀ • ξ (Z.action.position (r.returnBoost t) y))
    (hv : R.act (r.returnBoost t) v = c₀ • v)

include hx in
theorem OrbitalLift.contract (f : E) (t : ℝ) (J₀ : ℂ × E →ₗ[ℂ] V →ₗ[ℂ] V) :
    (∑ k, J₀ (modeLift (K.T (r.returnBoost t)) (A.shift f k))
      (ξ (Z.action.position (r.returnBoost t) (euclidAxis k)))) =
      ∑ j, J₀ (A.shift (K.T (r.returnBoost t) f) j) (ξ (euclidAxis j)) := by
  have e (k) := hx (Z.action.position (r.returnBoost t) (euclidAxis k))
  simp_rw [e,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← K.shift]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    LorentzAction.positionEntry]

include hx in
theorem OrbitalLift.factor (f : E) (t : ℝ) (J₀ : ℂ × E →ₗ[ℂ] V →ₗ[ℂ] V)
    (X : Fin 4 → V) (c : ℂ)
    (e : ∀ k, R.act (r.returnBoost t) (X k) =
      c • J₀ (modeLift (K.T (r.returnBoost t)) (A.shift f k))
        (ξ (Z.action.position (r.returnBoost t) (euclidAxis k)))) :
    R.act (r.returnBoost t) (∑ k, X k) =
      c • ∑ j, J₀ (A.shift (K.T (r.returnBoost t) f) j) (ξ (euclidAxis j)) := by
  rw [map_sum,← K.contract r hx]
  simp only [e,Finset.smul_sum]

#print axioms XuGap.OrbitalLift.contract
#print axioms XuGap.OrbitalLift.factor

end XuGap
