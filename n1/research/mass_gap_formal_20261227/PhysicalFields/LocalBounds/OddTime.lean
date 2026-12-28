import LocalBounds.TimeEndpoint
import LocalBounds.CanonicalTranslation
import LocalBounds.PhysicalProjection

/-!
Only a compressed column of the time average is identified.  The
unprojected local vector comes from the actual time line field, whereas
the raw column is kept at a fixed bounded energy.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {g : Generators m} {K : Set Four} {d : ℝ}

theorem Compose.time_split (t : ℝ) :
    Spectral.split (t • Continuum.basis 0) = (t,0) := by
  have e : Spectral.split (Continuum.basis 0) = (1,0) := by
    apply Prod.ext
    · change Continuum.basis 0 0 = 1
      simp [Continuum.basis]
    · ext i
      change Continuum.basis 0 i.succ = 0
      simp [Continuum.basis]
  rw [map_smul,e]
  simp

theorem Compose.left_time_flow (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hd : 0 < d) (t : ℝ) :
    (m.tr d).L (t • Continuum.basis 0) = (B.flow hd.le).U t := by
  ext v
  rw [(cut_extensions g hd _ v).1,physical_cut g B action hd.le,
    action,neg_neg,Model.U,time_split]
  rfl

theorem Compose.point_time_flow (g : Generators m)
    (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hd : 0 < d)
    (A : Point s) (b : ContDiffBump (0:ℝ)) :
    timeAverage b (B.flow hd.le).U (A.block d s.Ω) =
      s.P d ((lineOperator g pos A (timeBump b) 0).act s.Ω) := by
  let Q := lineOperator g pos A (timeBump b) 0
  have eq : s.compress hd.le Q s.Ω = s.P d (Q.act s.Ω) := by
    change s.P d (Q.act (s.cut.core hd.le s.Ω)) = _
    rw [show s.cut.core hd.le s.Ω = s.Ω from Subtype.ext (s.fix hd.le)]
  rw [← eq]
  unfold Q
  rw [line_cut g pos A _ hd, timeAverage_apply b (B.flow hd.le).cont]
  simp only [zero_add]
  rw [ContinuousLinearMap.integral_apply (time_block_int A (timeBump b) m d)]
  apply integral_congr_ae
  filter_upwards with t
  have vac : (m.tr d).R (t • Continuum.basis 0) s.Ω = (s.Ω:H) := by
    rw [(cut_extensions g hd _ _).2,s.fix hd.le,ground_fixed g,sub_self,zero_add]
  rw [ContinuousLinearMap.smul_apply,Translations.orbit,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,vac,left_time_flow g B action hd]
  change _ = (b.normed volume t : ℂ) • _
  rw [Complex.coe_smul]

theorem Compose.projection_time_flow (B : Boosts S) (hd : 0 ≤ d) (b : ContDiffBump (0:ℝ))
    (hK : MeasurableSet K) (v : H) :
    timeAverage b (B.flow hd).U (S.proj K v) =
      S.proj K (timeAverage b (B.flow hd).U v) := by
  have hm : MeasurableSet (low d) := measurableSet_le measurable_fst measurable_const
  have eq : S.proj K (S.P d v) = S.P d (S.proj K v) := by
    rw [Model.P,S.inter hK hm,S.inter hm hK,inter_comm]
  let u := B.flow hd
  rw [timeAverage_apply b u.cont,timeAverage_apply b u.cont,
    ← (S.proj K).integral_comp_comm (timeAverage_integrable b (u.cont.clm_apply continuous_const))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [← Complex.coe_smul, map_smul]
  congr 1
  change S.L d (t,0) (S.proj K v) = S.proj K (S.L d (t,0) v)
  rw [Model.L,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,
    map_add,map_sub,S.comm hK,eq]

theorem Compose.point_window_flow (g : Generators m)
    (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hd : 0 < d)
    (A : Point s) (b : ContDiffBump (0:ℝ)) (hK : MeasurableSet K)
    (sub : ∀ p ∈ K, p.1 ≤ d) :
    timeAverage b (B.flow hd.le).U (S.proj K (A.block d s.Ω)) =
      S.proj K ((lineOperator g pos A (timeBump b) 0).act s.Ω) := by
  rw [projection_time_flow B hd.le b hK,point_time_flow g pos B action hd,
    physical_cut g B action hd.le,Model.P]
  exact S.nested hK (measurableSet_le measurable_fst measurable_const) sub _

#print axioms XuGap.Compose.time_split
#print axioms XuGap.Compose.left_time_flow
#print axioms XuGap.Compose.point_time_flow
#print axioms XuGap.Compose.projection_time_flow
#print axioms XuGap.Compose.point_window_flow
end XuGap
