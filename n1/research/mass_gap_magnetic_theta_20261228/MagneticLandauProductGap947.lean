import Mathlib

namespace XuGap.MagneticLandauProductGap947
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Orthogonal component decomposition for two physical commuting ground
projections. This applies to partial projections defined by the actual
finite Landau residue frames, after the slice-domain/Fubini proof. -/
theorem product_projection_bound
    (P Q : E →L[ℂ] E)
    (hP : ∀ x, P (P x)=P x)
    (hPs : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ)
    (f : E) :
    ‖f-P (Q f)‖^2 ≤ ‖f-P f‖^2+‖f-Q f‖^2 := by
  have hp (x : E) : ⟪x-P x,P x⟫_ℂ = 0 := by
    rw [inner_sub_left,hPs,hP]
    exact sub_self _
  have hn (x : E) : ‖P x‖^2 ≤ ‖x‖^2 := by
    have he : x-P x+P x=x := by abel
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x-P x) (P x) (hp x)
    rw [he] at h
    linarith [sq_nonneg ‖x-P x‖]
  have ho : ⟪f-P f,P (f-Q f)⟫_ℂ = 0 := by
    rw [inner_sub_left,hPs,hP]
    exact sub_self _
  have he : f-P f+P (f-Q f)=f-P (Q f) := by
    rw [map_sub]
    abel
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f-P f) (P (f-Q f)) ho
  rw [he] at h
  linarith [hn (f-Q f)]

/-- The common ground projection is exactly the fixed intersection;
no extra zero-mode direction appears at the product step. -/
theorem common_projection_fixed_iff
    (P Q : E →L[ℂ] E) (hP : ∀ x, P (P x)=P x)
    (hQ : ∀ x, Q (Q x)=Q x) (hcomm : ∀ x, P (Q x)=Q (P x))
    (f : E) :
    P (Q f)=f ↔ P f=f ∧ Q f=f := by
  constructor
  · intro hf
    have hp := hP (Q f)
    rw [hf] at hp
    have hq := hQ (P f)
    have hqp : Q (P f)=f := (hcomm f).symm.trans hf
    rw [hqp] at hq
    exact ⟨hp,hq⟩
  · rintro ⟨hp,hq⟩
    rw [hq,hp]

/-- Exact Landau product floor: two slice energy bounds on the original
vector and the CAR energy identity imply one relative gap. Neither D_i
nor D is assumed to be a bounded map on the ambient Hilbert space. -/
theorem landau_product_gap
    (P Q : E →L[ℂ] E)
    (hP : ∀ x, P (P x)=P x)
    (hPs : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ)
    (f : E) (g g1 g2 e e1 e2 : ℝ)
    (hg : 0 ≤ g) (hg1 : g ≤ g1) (hg2 : g ≤ g2)
    (h1 : g1^2*‖f-P f‖^2 ≤ e1)
    (h2 : g2^2*‖f-Q f‖^2 ≤ e2)
    (henergy : e=e1+e2) :
    g^2*‖f-P (Q f)‖^2 ≤ e := by
  have hb := product_projection_bound P Q hP hPs f
  have h' := mul_le_mul_of_nonneg_left hb (sq_nonneg g)
  have hg1' : g^2 ≤ g1^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hg1) (show 0 ≤ g1+g by linarith)]
  have hg2' : g^2 ≤ g2^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hg2) (show 0 ≤ g2+g by linarith)]
  have a1 := mul_le_mul_of_nonneg_right hg1' (sq_nonneg ‖f-P f‖)
  have a2 := mul_le_mul_of_nonneg_right hg2' (sq_nonneg ‖f-Q f‖)
  linarith

end
end XuGap.MagneticLandauProductGap947
#print axioms XuGap.MagneticLandauProductGap947.product_projection_bound
#print axioms XuGap.MagneticLandauProductGap947.common_projection_fixed_iff
#print axioms XuGap.MagneticLandauProductGap947.landau_product_gap
