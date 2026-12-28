import Mathlib
namespace XuGap.NativeSmoothSignedCorner947
section
variable {A:Type*} [NormedRing A]

/-- The two signed short reference routes at one fixed corner.
All estimates are on the same actual midpoint field and true
translated links. No branch of a logarithmic inverse is involved. -/
theorem smooth_signed_corner (a b a' b':A) (h C:ℝ) (hh:0≤h) (hC:0≤C)
    (ha:‖a‖≤1) (hb:‖b‖≤1)
    (ha0:‖a-1‖≤C*h) (hb0:‖b-1‖≤C*h)
    (ha1:‖a-a'‖≤C*h^2) (hb1:‖b'-b‖≤C*h^2):
    ‖a*b'-b*a'‖≤(2*C+2*C^2)*h^2:=by
  have he:a*b'-b*a'=a*(b'-b)+(a*b-b*a)+b*(a-a'):=by noncomm_ring
  have hc:a*b-b*a=(a-1)*(b-1)-(b-1)*(a-1):=by noncomm_ring
  have h1:‖a*(b'-b)‖≤C*h^2:=by
    exact (norm_mul_le _ _).trans ((mul_le_mul ha hb1 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have h2:‖a*b-b*a‖≤2*C^2*h^2:=by
    rw [hc]
    refine (norm_sub_le _ _).trans ?_
    have h1:‖(a-1)*(b-1)‖≤(C*h)*(C*h):=(norm_mul_le _ _).trans
      (mul_le_mul ha0 hb0 (norm_nonneg _) (mul_nonneg hC hh))
    have h2:‖(b-1)*(a-1)‖≤(C*h)*(C*h):=(norm_mul_le _ _).trans
      (mul_le_mul hb0 ha0 (norm_nonneg _) (mul_nonneg hC hh))
    nlinarith
  have h3:‖b*(a-a')‖≤C*h^2:=by
    exact (norm_mul_le _ _).trans ((mul_le_mul hb ha1 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  rw [he]
  have hn:=norm_add_le (a*(b'-b)+(a*b-b*a)) (b*(a-a'))
  have hnorm:=norm_add_le (a*(b'-b)) (a*b-b*a)
  linarith [hn,hnorm,h1,h2,h3]

theorem smooth_signed_loop (p q qi:A) (δ:ℝ) (hq:q*qi=1) (hqi:‖qi‖≤1)
    (h:‖p-q‖≤δ):‖p*qi-1‖≤δ:=by
  rw [←hq,←sub_mul]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul h hqi (norm_nonneg _) (le_trans (norm_nonneg _) h)).trans_eq (mul_one _)

end
end XuGap.NativeSmoothSignedCorner947
#print axioms XuGap.NativeSmoothSignedCorner947.smooth_signed_corner
#print axioms XuGap.NativeSmoothSignedCorner947.smooth_signed_loop
