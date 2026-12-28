import XuGap.SurfaceTrace

/-!
# The weighted radial expansion on every transverse half-unit segment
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
variable {ω : UnitSphere₃} {p : ℂ × E}
variable {A O Y} (hw : ω.val 0 = 0) (hp : ⟪ω.val,spinRay u⟫_ℝ = 0) (T : CapLift Z.action)
variable (W : SurfaceRemainders Y A O s)

theorem transverse_halfSite (hn : ‖x‖ = 1/2) (hx : ⟪spaceVector x,spinRay u⟫_ℝ = 0) :
    ∃ ω : UnitSphere₃, ω.val 0 = 0 ∧ ⟪ω.val,spinRay u⟫_ℝ = 0 ∧ halfSite ω = x := by
  have h : ‖(2:ℝ) • spaceVector x‖ = 1 := by
    rw [norm_smul,spaceVector_norm,hn]
    norm_num
  refine ⟨⟨(2:ℝ) • spaceVector x,h⟩,?_,?_,?_⟩
  · exact mul_zero _
  · rw [real_inner_smul_left,hx,mul_zero]
  rw [halfSite,map_smul,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]
  rfl

include W src hw hu hp T in
omit [FiniteDimensional ℂ E] [Fintype α] in
theorem SurfaceRemainders.radial_at (P : PointParity R) :
    Nonempty (ShortExpansion J (Y.logPrimitive u (halfSite ω) s)) := by
  have m := Y.motion T src P.axial (B.rest hu) (halfSite_normal hw hp)
  have q := C.annular_M m (halfSite_ne hw)
  exact (W.curl ω hw u hu hp).short (radialSeries O.c) _ W.local_c.radial
    (fun t => WilsonTable.curl_sum t) q

include W src T in
omit [FiniteDimensional ℂ E] [Fintype α] in
theorem SurfaceRemainders.radial (P : PointParity R) : ShortRadial Y s := by
  intro x hn u hu hx
  obtain ⟨ω,hw,hp,rfl⟩ := transverse_halfSite hn hx
  exact W.radial_at src hu hw hp T P

#print axioms XuGap.transverse_halfSite
#print axioms XuGap.SurfaceRemainders.radial_at
#print axioms XuGap.SurfaceRemainders.radial

end XuGap
