import LocalBounds.WordStrong
import LocalBounds.TestColumns

/-!
For actual words the limiting average can be reached by real time
averages of the original paired columns. The integral is over full-space
vectors, justified by strong continuity and physical finite-band identities.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)


def Compose.movePair (m : Motion s) (x : Spacetime) (p : H × H) : H × H :=
  (m.U (-x) p.1,m.U (-x) p.2)

theorem Compose.move_pair_integrable (m : Motion s) (f : TimeTest) (p : H × H) :
    Integrable (fun t : ℝ => f t • movePair m (t • basis 0) p) := by
  have hc : Continuous (fun t : ℝ => movePair m (t • basis 0) p) :=
    ((m.strong p.1).prodMk (m.strong p.2)).comp (continuous_id.smul continuous_const).neg
  refine (f.integrable.norm.mul_const ‖p‖).mono'
    (f.continuous.smul hc).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_smul,movePair,Prod.norm_def,Prod.norm_def,m.unit_norm,m.unit_norm]

theorem Compose.raw_average (f : TimeTest) (A : Point s) (v : H)
    (hv : ∀ e, 0 < e → A.block e s.Ω = s.P e v) :
    ((lineOperator g pos A f 0).act s.Ω : H) =
      ∫ t : ℝ, f t • m.U (-(t • basis 0)) v := by
  have hi : Integrable (fun t : ℝ => f t • m.U (-(t • basis 0)) v) := by
    have hc : Continuous (fun t : ℝ => m.U (-(t • basis 0)) v) :=
      (m.strong v).comp (continuous_id.smul continuous_const).neg
    refine (f.integrable.norm.mul_const ‖v‖).mono'
      (f.continuous.smul hc).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_smul,m.unit_norm]
  refine tendsto_nhds_unique ((strong s.cut s.dense _).congr' ?_) (strong s.cut s.dense _)
  filter_upwards [eventually_gt_atTop 0] with e he
  have eq : s.compress he.le (lineOperator g pos A f 0) s.Ω =
      s.P e ((lineOperator g pos A f 0).act s.Ω) := by
    change s.P e ((lineOperator g pos A f 0).act (s.cut.core he.le s.Ω)) = _
    rw [show s.cut.core he.le s.Ω = s.Ω from Subtype.ext (s.fix he.le)]
  rw [← eq,line_cut g pos A f he,← (s.P e).integral_comp_comm hi]
  simp only [zero_add]
  rw [ContinuousLinearMap.integral_apply (time_block_int A f m e)]
  apply integral_congr_ae
  filter_upwards with t
  have fix : s.P e (A.block e s.Ω) = A.block e s.Ω := by rw [hv e he,s.cut.idem e he.le]
  rw [ContinuousLinearMap.smul_apply,tr_orbit_vac g he _ _ fix,hv e he,map_smul,
    ← ContinuousLinearMap.mul_apply,(ambient_reduce m he.le _).symm.eq]
  rfl

theorem Compose.raw_block (A : Point s) (U : Ops D)
    (h : ∀ u v, A.form u v = ⟪u,U.act v⟫_ℂ) (e : ℝ) (he : 0 < e) :
    A.block e s.Ω = s.P e (U.act s.Ω) := by
  apply ext_inner_left ℂ
  intro x
  rw [Point.matrix _ he,h,show s.cut.core he.le s.Ω = s.Ω from Subtype.ext (s.fix he.le),
    ← s.cut.hermitian e he.le]
  rfl

theorem Compose.word_average (h : wholeBounds s W M n) (j : ℕ) (b : ContDiffBump (0:ℝ)) :
    vacPair s (lineOperator g pos (wordPoint h j) (timeBump b) 0) =
      ∫ t : ℝ, timeBump b t • movePair m (t • basis 0) (vacPair s (W j)) := by
  have hi := move_pair_integrable m (timeBump b) (vacPair s (W j))
  have ht : ∀ u v, (oppositePoint (wordPoint h j)).form u v = ⟪u,(W j).dagger.act v⟫_ℂ := by
    intro u v
    change conj ⟪v,(W j).act u⟫_ℂ = _
    rw [inner_conj_symm,(W j).pair]
  rw [point_pair]
  apply Prod.ext
  · exact (raw_average g pos _ _ _ (raw_block (wordPoint h j) (W j) (fun _ _ => rfl))).trans
      ((ContinuousLinearMap.fst ℂ H H).integral_comp_comm hi)
  · exact (raw_average g pos _ _ _ (raw_block _ (W j).dagger ht)).trans
      ((ContinuousLinearMap.snd ℂ H H).integral_comp_comm hi)

#print axioms XuGap.Compose.move_pair_integrable
#print axioms XuGap.Compose.raw_average
#print axioms XuGap.Compose.raw_block
#print axioms XuGap.Compose.word_average
end XuGap
