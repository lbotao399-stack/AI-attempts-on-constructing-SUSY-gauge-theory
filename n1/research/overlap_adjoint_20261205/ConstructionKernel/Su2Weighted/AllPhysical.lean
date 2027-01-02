import Su2Weighted.Flow

/-! All original rotations on the two rectangular averages, the full Gram correction and both fine kernels. The first direction length vanishes exactly for a trivial rotation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {t M m β : ℝ}

theorem marked_wilson (U : Config n) (h : 0 ≤ M) {f : Site n → ℝ}
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) 384 (slots f) (slots f) wilsonH := by
  have hs := width_small h
  apply typed_response _ _ (width_pos h) (by linarith) (by norm_num) wilson_actual
    (fun Z _ => analytic_wilson Z)
  exact fun _ _ _ he _ _ => trace_wilson he ht (by linarith) hf

theorem marked_dirac {U : Config n} (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) {f : Site n → ℝ} (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) (15360000 * (1+M)) (slots f) (slots f) (fun V => massive V m) := by
  have hn := hm.trans hM
  have hs := width_small hn
  apply typed_response (F:=fun Z => dirac m (wilson Z)) _ _ (width_pos hn)
    (by linarith) (by positivity) (fun V => by simp only [wilson_actual,actual_dirac])
  · intro Z hz
    exact analytic_dirac m (analytic_wilson Z) ((plain_ball h (hz.trans hs)).2.trans_lt (by norm_num))
  exact fun _ _ _ => dirac_response h hm hM ht hp hf

variable {U : Config (n*3)} {f : Site (n*3) → ℝ}

theorem marked_average (U : Config (n*3)) (h : 0 ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) 49152 (slots (coarse f)) (slots f) average ∧
    Physical U (width M) 49152 (slots f) (slots (coarse f)) (fun V => (average V)ᵀ) ∧
    Physical U (width M) 196608 (slots f) (slots f) (fun V => (average V)ᵀ * average V) := by
  have hs := width_small h
  have hu : width M ≤ 1 := by linarith
  have ha (Z : Links (n*3)) (hz : ‖Z-actual U‖ ≤ width M) := link_small U (hz.trans hu)
  refine ⟨?_,?_,?_⟩
  · apply typed_response _ _ (width_pos h) hu (by norm_num) avg_actual (fun Z _ => analytic_avg Z)
    exact fun _ W Z he hw hz => trace_avg he (ha W hw) (ha Z hz) ht (by linarith) hf
  · apply typed_response (F:=fun Z => (avg Z)ᵀ) _ _ (width_pos h) hu (by norm_num)
      (fun V => by simp only [avg_actual]) (fun Z _ => analytic_transpose (analytic_avg Z))
    exact fun _ W Z he hw hz => trace_back he (ha W hw) (ha Z hz) ht (by linarith) hf
  apply typed_response (F:=fun Z => (avg Z)ᵀ * avg Z) _ _ (width_pos h) hu (by norm_num)
    (fun V => by simp only [avg_actual]) (fun Z _ => analytic_product (analytic_transpose (analytic_avg Z))
      (analytic_avg Z))
  exact fun _ _ _ => avg_response h ht hp hf

theorem marked_lift (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) (16000000 * (1+M)) (slots f) (slots f) (fun V => lifted V m) ∧
    Physical U (width M) (6400000000000000 * (1+M)) (slots f) (slots f) (fun V => (lifted V m)⁻¹) := by
  have hn := hm.trans hM
  have hs := width_small hn
  constructor
  · apply typed_response (F:=full m) _ _ (width_pos hn) (by linarith) (by positivity)
      (fun V => full_actual V m) (fun Z hz => (analytic_ball h hm hM hz).1)
    exact fun _ _ _ => full_response h hm hM ht hp hf
  apply typed_response (F:=fun Z => (full m Z)⁻¹) _ _ (width_pos hn) (by linarith) (by positivity)
    (fun V => by simp only [full_actual]) (fun Z hz => (analytic_ball h hm hM hz).2)
  exact fun _ _ _ => inverse_response h hm hM ht hp hf

end XuGap.Su2Construction.Weighted
end
