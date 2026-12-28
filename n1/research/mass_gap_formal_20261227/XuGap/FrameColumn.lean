import XuGap.PhysicalSpectrum

/-!
# Removing the short time average on the projected vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)
variable [CompleteSpace H]
variable {Ω : H} (e : GapScale) {D : ℝ → H →L[ℂ] H} {m : ℕ} {C : ℝ}
    (hg : S.cut 0 Ω = Ω) (h : SliceGrowth D m C)
    {P : S.resolution.smooth → S.resolution.smooth → ℂ}

omit [CompleteSpace H] in
theorem JointSpectrum.spatial_cut :
    (S.rescale e).spatialSpec.P {p | p.1 ≤ 1} = S.cut e := by
  rw [(S.rescale e).spatial_unit,S.rescale_cut,mul_one]

theorem JointSpectrum.column_vacuum (b : ContDiffBump (0:ℝ)) (he : SliceEntry S e D P) :
    (S.rescale e).spatialSpec.P {p | p.1 ≤ 1} (S.timeColumn e hg h (timeBump b) 0 Ω) =
    timeAverage b (S.boostCuts hg e).forward.U (D 1 Ω) := by
  let p := S.boostCuts hg e
  have hi : Integrable (fun t => b.normed volume t • (p.forward.U t *
      S.spatialSlice e D 0 0 * p.backward.U t)) :=
    timeAverage_integrable b ((p.forward.cont.mul continuous_const).mul p.backward.cont)
  have h0 : S.spatialSlice e D 0 0 = D 1 := by
    have a := he.compress 1 one_pos
    rw [one_mul] at a
    rw [S.spatial_origin,map_zero,smul_zero,S.transport_zero,a]
  rw [S.spatial_cut,← ContinuousLinearMap.mul_apply,S.timeColumn_unit e hg h,
    ContinuousLinearMap.integral_apply hi,timeAverage_apply b p.forward.cont]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,h0]
  change _ • (p.forward.U t (D 1 (p.U 0 (-t) Ω))) = _
  rw [p.fixed]

theorem JointSpectrum.column_frame {r : ℝ} (he : SliceEntry S e D P)
    (hv : Nonempty (VacuumOrbit (S.rescale e).spatialSpec r
      (S.timeColumn e hg h (timeBump columnBump) 0 Ω)
      (S.timeColumn e hg h.star (timeBump columnBump) 0 Ω))) :
    ∃ B : InteriorFrame H, B.T = (S.rescale e).spatialSpec ∧ B.b = D 1 Ω := by
  obtain ⟨V⟩ := hv
  refine ⟨{
    T := (S.rescale e).spatialSpec
    R := r
    b := D 1 Ω
    v := S.timeColumn e hg h (timeBump columnBump) 0 Ω
    w := S.timeColumn e hg h.star (timeBump columnBump) 0 Ω
    orbit := V
    flow := (S.boostCuts hg e).forward
    f := columnBump
    short := by norm_num [columnBump]
    smear := S.column_vacuum e hg h columnBump he
    subset := ?_
    comm := ?_
  },rfl,rfl⟩
  · intro K hk hs x
    rw [(S.rescale e).spatial_unit,← ContinuousLinearMap.mul_apply,
      (S.rescale e).spatial_subset hk hs]
  intro K hk t x
  exact DFunLike.congr_fun (S.borel_commute ((spectralEvent_bounded hk).rescale e)
    ((scaledClock e 0).phase_bounded t)).eq x

#print axioms XuGap.JointSpectrum.spatial_cut
#print axioms XuGap.JointSpectrum.column_vacuum
#print axioms XuGap.JointSpectrum.column_frame

end XuGap
