import Mathlib
namespace XuGap.ActualMagneticStationaryProjection
noncomputable section
open scoped InnerProductSpace
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Stationary graph geometry: H is the actual occupied projection,
C=(1-H)G H the stationary tangent, and F the projection onto
(1+C)ran H. The bound is linear in the genuine graph error. -/
theorem stationary_projection_error (H F C:V→L[ℂ] V)
    (hHstar:star H=H) (hFstar:star F=F)
    (hH:‖H‖≤1) (hF:‖F‖≤1) (hFcom:‖1-F‖≤1)
    (hgraph:(1-H)*F=C*H*F)
    (hincl:(1-F)*(1+C)*H=0) :
    ‖F-H‖≤2*‖C‖ := by
  have h1 : ‖(1-H)*F‖≤‖C‖ := by
    rw [hgraph]
    calc
      ‖C*H*F‖ ≤ ‖C*H‖*‖F‖ := norm_mul_le _ _
      _ ≤ ‖C‖*‖H‖*‖F‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖C‖*1*1 := by gcongr
      _ = _ := by ring
  have he : (1-F)*H=-(1-F)*C*H := by
    rw [mul_add,add_mul,mul_one] at hincl
    exact eq_neg_of_add_eq_zero_left hincl
  have h2 : ‖(1-F)*H‖≤‖C‖ := by
    rw [he,neg_mul,neg_mul,norm_neg]
    calc
      ‖(1-F)*C*H‖ ≤ ‖(1-F)*C‖*‖H‖ := norm_mul_le _ _
      _ ≤ ‖1-F‖*‖C‖*‖H‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1*‖C‖*1 := by gcongr
      _ = _ := by ring
  have h3 : ‖H*(1-F)‖≤‖C‖ := by
    have he' : star ((1-F)*H)=H*(1-F) := by
      rw [star_mul,star_sub,star_one,hHstar,hFstar]
    rw [←he',norm_star]
    exact h2
  have hex : F-H=(1-H)*F-H*(1-F) := by noncomm_ring
  rw [hex]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h3).trans_eq (by ring))

end
end XuGap.ActualMagneticStationaryProjection
#print axioms XuGap.ActualMagneticStationaryProjection.stationary_projection_error
