import XuGap.GradedNet
import XuGap.SpinOnBand

/-!
# Reduction of the small-region bound to Hermitian contractions

Both parts of a local even contraction remain local even contractions.
Only the final estimate loses a factor two.
-/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Submodule ℂ H} {d : Dense (D : Set H)}
  {g : Grading D} {M : Set (CoreField D)} {b : Bool} {X : H →L[ℂ] H}

theorem LocalEven.star_closed (h : LocalEven (localTests d M g b) X) :
    LocalEven (localTests d M g b) (star X) := by
  obtain ⟨hx,hg⟩ := even_iff_observed.mp h
  refine even_iff_observed.mpr ⟨hx.adjoint_closed,fun x => ?_⟩
  change adjoint X (g.sign x) = g.sign (adjoint X x)
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right,← adjoint_inner_left g.sign,← adjoint_inner_left g.sign,
    adjoint_inner_right,g.hermitian,hg]

theorem LocalEven.parts (h : LocalEven (localTests d M g b) X) :
    LocalEven (localTests d M g b) (realPart X) ∧
    LocalEven (localTests d M g b) (imaginaryPart X) := by
  rw [realPart_apply_coe,imaginaryPart_apply_coe]
  constructor <;> intro p hp v <;>
    simp only [smul_apply,add_apply,sub_apply,h p hp,h.star_closed p hp,map_add,map_sub,
      map_smul,map_smul_of_tower]

def centeredOp (P : H →L[ℂ] H) (Ω : H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun A := compressed P A - ⟪Ω,A Ω⟫_ℂ • P
  map_add' A B := by
    simp only [compressed,mul_add,add_mul,add_apply,inner_add_right,add_smul]
    abel
  map_smul' z A := by
    simp only [compressed,mul_smul_comm,smul_mul_assoc,smul_apply,inner_smul_right,
      smul_sub,smul_smul,RingHom.id_apply]

theorem smallBall_of_hermitian {P : H →L[ℂ] H} {Ω : H} {ρ : ℝ}
    (h : ∀ A : H →L[ℂ] H, LocalEven (localTests d M g b) A →
      ‖A‖ ≤ 1 → adjoint A = A → ‖centeredOp P Ω A‖ ≤ ρ) :
    SmallBall P Ω (localTests d M g b) (2*ρ) := by
  intro A ha hb
  obtain ⟨hx,hy⟩ := ha.parts
  have h₁ := h _ hx ((realPart.norm_le A).trans hb) (realPart A).property
  have h₂ := h _ hy ((imaginaryPart.norm_le A).trans hb) (imaginaryPart A).property
  change ‖centeredOp P Ω A‖ ≤ _
  rw [← realPart_add_I_smul_imaginaryPart A,map_add,map_smul,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ (by
    exact (_root_.norm_smul Complex.I (centeredOp P Ω (imaginaryPart A))).trans_le
      (by rw [Complex.norm_I,one_mul]; exact h₂)))

#print axioms XuGap.LocalEven.star_closed
#print axioms XuGap.LocalEven.parts
#print axioms XuGap.smallBall_of_hermitian

end XuGap
