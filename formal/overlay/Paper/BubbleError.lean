import Paper.Bubble

/-! # Quadratic error of the even two-vertex fraction after subtraction

With t=q/r the error is bounded by 1664 t² times the color trace
divided by r⁴. This estimate concerns the principal symbol only. -/

namespace Paper.Wave
noncomputable section

lemma product_error {x y t : ℝ} (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) (ht : t^2 ≤ 1/16) :
    |denominator x t * denominator y t-1| ≤ 24*t^2 := by
  obtain ⟨_,_,a⟩ := denominator_bounds hx ht
  obtain ⟨p,q,b⟩ := denominator_bounds hy ht
  rw [show denominator x t * denominator y t-1 =
    (denominator x t-1)*denominator y t+(denominator y t-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ denominator y t by linarith)]
  refine (add_le_add (mul_le_mul a q (by linarith) (by positivity)) b).trans ?_
  nlinarith [sq_nonneg t]

theorem error {x y t : ℝ} (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) (ht : t^2 ≤ 1/16) :
    |subtracted x y t - (16*y^2*x^2-16*y^4+8*y^2)| ≤ 1664*t^2 := by
  let A := denominator x t
  let B := denominator y t
  have a : 9/16 ≤ A := (denominator_bounds hx ht).1
  have b : 9/16 ≤ B := (denominator_bounds hy ht).1
  have p : 0<A := by linarith
  have q : 0<B := by linarith
  have u : 81/256 ≤ A*B := by
    have r := mul_le_mul a b (by norm_num) p.le
    linarith
  have v : |(y^2+t^2)*(1+4*t^2)-y^2*(A*B)| ≤ 30*t^2 := by
    rw [show (y^2+t^2)*(1+4*t^2)-y^2*(A*B)=
      t^2*(1+4*t^2+4*y^2)-y^2*(A*B-1) by ring]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ t^2*(1+4*t^2+4*y^2)),abs_mul,
      abs_of_nonneg (sq_nonneg y)]
    have d : |A*B-1| ≤ 24*t^2 := product_error hx hy ht
    have e := mul_le_mul hy d (abs_nonneg _) zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left (show 1+4*t^2+4*y^2 ≤ 6 by linarith) (sq_nonneg t)]
  have f : |x^2-y^2| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have g : |1-B| ≤ 9*t^2 := by rw [abs_sub_comm]; exact (denominator_bounds hy ht).2.2
  have s : |16*((y^2+t^2)*(1+4*t^2)-y^2*(A*B))*(x^2-y^2)/(A*B)| ≤ 1536*t^2 := by
    rw [abs_div,abs_of_pos (mul_pos p q),div_le_iff₀ (mul_pos p q),abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<16)]
    apply le_trans (b:=16*(30*t^2)*1)
    · gcongr
    nlinarith [mul_le_mul_of_nonneg_left u (sq_nonneg t)]
  have l : |8*y^2*(1-B)/B| ≤ 128*t^2 := by
    rw [abs_div,abs_of_pos q,div_le_iff₀ q,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 8*y^2)]
    apply le_trans (b:=8*1*(9*t^2))
    · gcongr
    nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg t)]
  have e : subtracted x y t - (16*y^2*x^2-16*y^4+8*y^2) =
      16*((y^2+t^2)*(1+4*t^2)-y^2*(A*B))*(x^2-y^2)/(A*B)+8*y^2*(1-B)/B := by
    rw [subtracted]
    rw [show denominator x t=A from rfl,show denominator y t=B from rfl]
    field_simp
    ring
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add s l).trans (by linarith))

end
end Paper.Wave
