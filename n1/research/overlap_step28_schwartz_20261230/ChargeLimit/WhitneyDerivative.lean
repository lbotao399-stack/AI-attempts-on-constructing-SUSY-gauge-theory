import ChargeLimit.WhitneyBilinear

/-! The directional derivative of the minimized action. The comparison
at a pair of smooth profiles gains one derivative from each side. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

theorem cauchy_deficit (A B : Edges N) :
    remainder A B ^ 2 ≤ remainder A A * remainder B B := by
  have he (t : ℝ) : 0 ≤ remainder B B * (t*t) + (2 * remainder A B) * t + remainder A A := by
    have hp := rem_nonneg (A+t • B)
    rw [polar] at hp
    linarith only [hp]
  have h := discrim_le_zero he
  unfold discrim at h
  linarith only [h]

theorem mixed (A B : Edges N) : |remainder A B| ≤
    262160 * (roughness (curl A) * roughness (curl B)) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num)
    (mul_nonneg (roughness_nonneg _) (roughness_nonneg _)))
  rw [sq_abs,mul_pow,mul_pow,roughness_sq,roughness_sq]
  exact (cauchy_deficit A B).trans ((mul_le_mul (rem_le A) (rem_le B) (rem_nonneg B)
    (mul_nonneg (by norm_num) (variation _))).trans_eq (by ring))

lemma derivative {M : ℕ+} (L : Edges N →ₗ[ℝ] Faces M) (A B : Edges N) :
    HasDerivAt (fun t : ℝ => action (L (A+t • B)) / 2)
      (pairFaces (L A) (L B)) 0 := by
  have he (t : ℝ) : action (L (A+t • B)) / 2 =
      action (L A) / 2 + t * pairFaces (L A) (L B) + t^2 * (action (L B) / 2) := by
    rw [map_add,map_smul,← self,add_left,add_right,add_right,scale_left,scale_right,
      scale_right,scale_left,self,self,symmetry (L B)]
    ring
  simp_rw [he]
  have ht := hasDerivAt_id' (0:ℝ)
  simpa [Pi.add_def] using ((hasDerivAt_const (0:ℝ) (action (L A) / 2)).add
    (ht.mul_const (pairFaces (L A) (L B)))).add ((ht.pow 2).mul_const (action (L B)/2))

theorem force (A B : Edges N) :
    HasDerivAt (fun t : ℝ => schur (A+t • B) / 2) (induced A B) 0 :=
  derivative (minimizing N) A B

theorem original (A B : Edges N) :
    HasDerivAt (fun t : ℝ => energy (A+t • B) / 2) (wilson A B) 0 :=
  derivative (exterior N) A B

end ChargeLimit.Whitney
