import SelectedSector.CurrentProfile

/-! At radius u^5 the fourth time difference costs exactly u^15/u^16 before the uniform constants. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {P : CurrentProfile} {u C : ℝ} (W : CurrentWindow P u C)

theorem CurrentWindow.outer_bound (hu : 0 < u) (hc : 0 ≤ C) :
    |reflectedPulse ((u^4)⁻¹) W.outside| ≤ 16*C^2/u := by
  have a : Integrable P.χ := P.continuousχ.integrable_of_hasCompactSupport P.supported
  have result := outer_pulse (R:=u^5) (h:=(u^4)⁻¹) (C:=C)
      (f:=fun t z => (1-P.ζ z)*W.g 0 t z)
      (by positivity) (by positivity) a P.even (by
        intro z
        simp only [P.symmetric]
        rcases le_total 1 ‖z‖ with hz|hz
        · rw [W.inversion z hz,mul_neg]
        · simp [P.flat _ hz])
      (W.outside_integrable hu) (by
        intro z hz
        rcases le_total 1 ‖z‖ with hr|hr
        · obtain ⟨d,p⟩ := W.outer z hr hz
          refine ⟨fun k t => (1-P.ζ z)*W.g k t z,rfl,fun k hk t ht =>
            (d k hk t ht).const_mul _,?_⟩
          intro t ht
          rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (P.range z).2)]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (sub_le_self _ (P.range z).1)).trans (p t ht)
        · simp only [P.flat z hr,sub_self,zero_mul]
          exact ⟨fun _ _ => 0,rfl,fun _ _ t _ => hasDerivAt_const t (0:ℝ),
            fun _ _ => by simpa using hc⟩)
  apply result.trans
  calc
    _ ≤ (16*C*((u^4)⁻¹)^4)*((u^5)^3*C) := by gcongr; exact W.volume
    _ = 16*C^2/u := by field_simp; ring

#print axioms XuGap.SelectedSector.CurrentWindow.outer_bound
end XuGap.SelectedSector
