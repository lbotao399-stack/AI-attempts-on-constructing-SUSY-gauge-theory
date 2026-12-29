import XuGap.OriginalU11WordFlux851

/-! Original physical charges commute with energy spectral cuts and
cost at most a square root of the cut energy. This converts their
literal band bound into the seminorm regularity required by the
noncircular word-to-graph charge construction. -/
noncomputable section
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)

theorem originalU11RegularFromBands851
    (A:Module.End ℂ S.resolution.smooth) {C:ℝ} (hC:0≤C)
    (h:∀ (j:ℕ) (v:S.resolution.smooth),
      ‖S.resolution.band j (A v:H)‖≤C*(1+(j:ℝ))*‖S.resolution.band j v‖):
    ActualSeminormRegular S A:=by
  intro m
  refine ⟨m+1,C,hC,fun v=>?_⟩
  apply S.resolution.pieces.least
  intro j
  change (1+(j:ℝ))^m * ‖S.resolution.band j (A v:H)‖≤_
  calc
    _≤(1+(j:ℝ))^m*(C*(1+(j:ℝ))*‖S.resolution.band j v‖):=
      mul_le_mul_of_nonneg_left (h j v) (by positivity)
    _=C*((1+(j:ℝ))^(m+1)*‖S.resolution.band j v‖):=by rw [pow_succ]; ring
    _≤_:=mul_le_mul_of_nonneg_left (S.resolution.pieces.dom (m+1) j v) hC

theorem originalU11ChargeRegularFromBands851
    (A:Module.End ℂ S.resolution.smooth)
    (h:∀ (j:ℕ) (v:S.resolution.smooth),
      ‖S.resolution.band j (A v:H)‖≤2*Real.sqrt (1+(j:ℝ))*‖S.resolution.band j v‖):
    ActualSeminormRegular S A:=by
  apply originalU11RegularFromBands851 S A (C:=2) (by norm_num)
  intro j v
  refine (h j v).trans ?_
  have h0:1≤1+(j:ℝ):=le_add_of_nonneg_right (by positivity)
  have h1:Real.sqrt (1+(j:ℝ))≤1+(j:ℝ):=by
    have hsq:=Real.sq_sqrt (show 0≤1+(j:ℝ) from by positivity)
    nlinarith [Real.sqrt_nonneg (1+(j:ℝ))]
  gcongr

#print axioms XuGap.NativeSchwartz.originalU11RegularFromBands851
#print axioms XuGap.NativeSchwartz.originalU11ChargeRegularFromBands851
end XuGap.NativeSchwartz
