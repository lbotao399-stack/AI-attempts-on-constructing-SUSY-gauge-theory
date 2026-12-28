import XuGap.RotationEnergy

/-!
# Duality fixes both the linear action and the rotation of spacetime
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (A : LorentzAction J Λ) (g : Λ) (t : ∀ k, A.onMomenta g k 0 = k 0)

omit [CompleteSpace H] in
theorem LorentzAction.position_product (g h : Λ) (x : Momentum) :
    A.position (g*h) x = A.position g (A.position h x) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨k,rfl⟩ := (A.onMomenta (g*h)).surjective w
  rw [A.exact_dual,A.onMomenta_mul,A.exact_dual,A.exact_dual]

def LorentzAction.axesOfTime (A : LorentzAction J Λ) (g : Λ)
    (t : ∀ k, A.onMomenta g k 0 = k 0) : Momentum ≃ₗᵢ[ℝ] Momentum where
  toFun := A.onMomenta g
  invFun := (A.onMomenta g).symm
  left_inv := (A.onMomenta g).symm_apply_apply
  right_inv := (A.onMomenta g).apply_symm_apply
  map_add' x y := by
    apply ext_inner_left ℝ
    intro w
    obtain ⟨k,rfl⟩ := (A.position g).surjective w
    rw [A.exact_dual,inner_add_right,inner_add_right,A.exact_dual,A.exact_dual]
  map_smul' c x := by
    change A.onMomenta g (c • x) = c • A.onMomenta g x
    apply ext_inner_left ℝ
    intro w
    obtain ⟨k,rfl⟩ := (A.position g).surjective w
    rw [A.exact_dual,real_inner_smul_right,real_inner_smul_right,A.exact_dual]
  norm_map' := A.fixed_norm g t

omit [CompleteSpace H] in
include t in
theorem LorentzAction.fixed_position (x : Momentum) :
    A.position g x = A.axesOfTime g t x := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨k,rfl⟩ := (A.onMomenta g).surjective w
  rw [A.exact_dual]
  exact ((A.axesOfTime g t).inner_map_map x k).symm

#print axioms XuGap.LorentzAction.position_product
#print axioms XuGap.LorentzAction.fixed_position

end XuGap
