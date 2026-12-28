import XuGap.ScaledSpatial

/-!
# A narrow spatial average and the compression on the unit band

The error is controlled by the radius of the test, uniformly in the
chosen physical energy. Only the input and output waves on the first
interval enter the comparison with the unsmeared point.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem sandwich_change {A B A' B' X : H →L[ℂ] H} {L : ℝ}
    (ha : ‖A - A'‖ ≤ L) (hb : ‖B - B'‖ ≤ L)
    (ha' : ‖A'‖ ≤ 1) (hb' : ‖B‖ ≤ 1) :
    ‖A*X*B - A'*X*B'‖ ≤ 2 * L * ‖X‖ := by
  have h : A*X*B - A'*X*B' = (A-A')*X*B + A'*X*(B-B') := by
    rw [sub_mul,sub_mul,mul_sub]
    abel
  rw [h]
  have hu := (norm_mul_le ((A-A')*X) B).trans (mul_le_of_le_one_right (norm_nonneg _) hb')
  have hv := (norm_mul_le A' X).trans (mul_le_of_le_one_left (norm_nonneg _) ha')
  have h1 := hu.trans ((norm_mul_le _ X).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
  have h2 := (norm_mul_le (A'*X) (B-B')).trans (mul_le_mul hv hb (norm_nonneg _) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

variable (S : JointSpectrum H) {D : ℝ → H →L[ℂ] H} {C : ℝ} {m : ℕ}

def PointCompression (S : JointSpectrum H) (D : ℝ → H →L[ℂ] H) : Prop :=
  ∀ e, 0 < e → D e = S.cut e * D e * S.cut e

theorem PointCompression.unit (h : PointCompression S D) (e : GapScale) :
    spatialBlock S D e 0 0 0 0 = fifth D e 1 := by
  simp only [spatialBlock,neg_zero,S.wave_origin,Nat.cast_zero,add_zero,fifth,one_mul,
    mul_smul_comm,smul_mul_assoc,← h e e.property.1]

theorem FieldGrowth.unit_error (w : FieldGrowth D 5 C m) (e : GapScale) (x : Spatial) :
    ‖spatialBlock S D e 0 0 0 x - spatialBlock S D e 0 0 0 0‖ ≤
      4 * fifthConstant C m * ‖x‖ := by
  have ha : ‖S.sliceWave e 0 0 x - S.sliceWave e 0 0 0‖ ≤ 2 * ‖x‖ := by
    simpa using S.slice_change e 0 0 x 0
  have hb : ‖S.sliceWave e 0 (-0) (-x) - S.sliceWave e 0 (-0) (-0)‖ ≤ 2 * ‖x‖ := by
    simpa using S.slice_change e 0 0 (-x) 0
  refine (sandwich_change ha hb (S.slice_contract _ _ _ _) (S.slice_contract _ _ _ _)).trans ?_
  have hx := w.fifth_blocks e 0 0
  simp only [Nat.cast_zero,add_zero,one_pow,mul_one] at hx ⊢
  exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * (2 * ‖x‖))).trans_eq (by ring)

variable [CompleteSpace H]

theorem FieldGrowth.spatial_error (w : FieldGrowth D 5 C m) (hd : PointCompression S D)
    (b : ContDiffBump (0:Spatial)) (e : GapScale) :
    ‖fifth D e 1 - spatialAverage S D b e 0 0 0‖ ≤ 4 * fifthConstant C m * b.rOut := by
  rw [norm_sub_rev,← PointCompression.unit S hd e]
  let U := spatialBlock S D e 0 0 0
  have hi := spatialAverage_integrable S D b e 0 0 0
  have he : spatialAverage S D b e 0 0 0 - U 0 =
      ∫ x, b.normed volume x • (U x - U 0) := by
    simp_rw [smul_sub]
    rw [integral_sub hi (b.integrable_normed.smul_const _), b.integral_normed_smul]
    rfl
  rw [he]
  exact bump_norm b fun x hx => (FieldGrowth.unit_error S w e x).trans
    (mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) (fifthConstant_nonneg w.constant m)))

theorem spatial_bump {C r δ : ℝ} (hc : 0 ≤ C) (hr : 0 < r) (hd : 0 < δ) :
    ∃ b : ContDiffBump (0:Spatial), b.rOut ≤ r ∧ 4*C*b.rOut ≤ δ/4 := by
  let t := min r (δ/4/(1+4*C))
  have ht : 0 < t := lt_min hr (by positivity)
  have he : t*(1+4*C) ≤ δ/4 :=
    (le_div_iff₀ (by positivity : 0 < 1+4*C)).mp (min_le_right _ _)
  refine ⟨⟨t/2,t,by positivity,by linarith⟩,min_le_left _ _,?_⟩
  change 4*C*t ≤ _
  nlinarith

#print axioms XuGap.sandwich_change
#print axioms XuGap.PointCompression.unit
#print axioms XuGap.FieldGrowth.unit_error
#print axioms XuGap.FieldGrowth.spatial_error
#print axioms XuGap.spatial_bump

end XuGap
