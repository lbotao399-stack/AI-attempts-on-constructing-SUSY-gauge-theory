import XuGap.SpecialTensor

/-!
# The spin action and the entire translation pairing

The spin law on the null directions determines the real linear
transformation of all momentum variables.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {g : Λ} {u v : WeylPair} {x k : Momentum} {E : ℝ}

theorem spinPair_all (B : SpinKinematics Z.action) (g : Λ) (k x : Momentum) :
    ⟪Z.action.onMomenta g k,Z.action.position g x⟫_ℝ = ⟪k,x⟫_ℝ := by
  have h : x ∈ Submodule.span ℝ (range spinRay) := by rw [ray_span]; exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem t a =>
    obtain ⟨u,rfl⟩ := a
    rw [B.position]
    exact B.pair g k u
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,inner_add_right,hx,hy,inner_add_right]
  | smul r x _ hx => rw [map_smul,inner_smul_right,hx,inner_smul_right]

def SpinKinematics.linearMomenta (B : SpinKinematics Z.action) (g : Λ) :
    Momentum ≃ₗ[ℝ] Momentum where
  toEquiv := (Z.action.onMomenta g).toEquiv
  map_add' x y := by
    change Z.action.onMomenta g (x+y) = Z.action.onMomenta g x + Z.action.onMomenta g y
    apply ext_inner_right ℝ
    intro t
    obtain ⟨u,rfl⟩ := (Z.action.position g).surjective t
    rw [inner_add_left,spinPair_all B,spinPair_all B,spinPair_all B,inner_add_left]
  map_smul' r x := by
    change Z.action.onMomenta g (r • x) = r • Z.action.onMomenta g x
    apply ext_inner_right ℝ
    intro t
    obtain ⟨u,rfl⟩ := (Z.action.position g).surjective t
    rw [inner_smul_left,spinPair_all B,spinPair_all B,inner_smul_left]

#print axioms XuGap.spinPair_all

end XuGap
