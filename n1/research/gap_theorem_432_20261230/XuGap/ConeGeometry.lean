import XuGap.BoostGeometry
import XuGap.SpatialSpectrum
import XuGap.Spectrum

/-!
# The boosted timelike band and its punctured cone strip

The strip is open on the light-cone side, including at the origin.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def pole : Spatial := EuclideanSpace.single 2 1

def coneStrip (r : ℝ) : Set (ℝ × Spatial) :=
  {p | ‖p.2‖ < p.1 ∧ p.1 - ‖p.2‖ ≤ r}

def thinBand (E : ℝ) : Set (ℝ × Spatial) :=
  {p | ‖p.2‖ < p.1 ∧ p.1 ≤ 1 ∧ |p.2 0| ≤ E ∧ |p.2 1| ≤ E ∧ p.1 - p.2 2 ≤ 2*E^2}

theorem coneStrip_measurable (r : ℝ) : MeasurableSet (coneStrip r) :=
  by
    unfold coneStrip
    simp only [Set.setOf_and]
    exact (isOpen_lt continuous_snd.norm continuous_fst).measurableSet.inter
      (isClosed_le (continuous_fst.sub continuous_snd.norm) continuous_const).measurableSet

theorem thinBand_measurable (E : ℝ) : MeasurableSet (thinBand E) := by
  unfold thinBand
  simp only [Set.setOf_and]
  refine (isOpen_lt (by fun_prop) continuous_fst).measurableSet.inter
    ((isClosed_le continuous_fst continuous_const).measurableSet.inter
      ((isClosed_le (by fun_prop) continuous_const).measurableSet.inter
        ((isClosed_le (by fun_prop) continuous_const).measurableSet.inter
          (isClosed_le (by fun_prop) continuous_const).measurableSet)))

theorem spatial_sq (x : Spatial) : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]

theorem spatial_abs (x : Spatial) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

variable {p : ℝ × Spatial} {E : ℝ}

theorem thin_strip (h : p ∈ thinBand E) : p ∈ coneStrip (2*E^2) := by
  have u := (le_abs_self _).trans (spatial_abs p.2 2)
  exact ⟨h.1,(sub_le_sub_left u _).trans h.2.2.2.2⟩

theorem thin_radius (he : 0 < E) (he' : E ≤ 1) (h : p ∈ thinBand E) :
    ‖p.2 - p.1 • pole‖ ≤ 3*E := by
  obtain ⟨h0,_,h1,h2,h3⟩ := h
  have hp : |p.2 2 - p.1| ≤ 2*E := by
    rw [abs_of_neg (sub_neg.mpr (((le_abs_self _).trans (spatial_abs p.2 2)).trans_lt h0))]
    nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [spatial_sq]
  simp [PiLp.sub_apply,PiLp.smul_apply,pole]
  nlinarith [sq_le_sq.mpr (h1.trans (le_abs_self E)),
    sq_le_sq.mpr (h2.trans (le_abs_self E)),sq_le_sq.mpr (hp.trans (le_abs_self _))]

theorem boost_timelike {k : Momentum}
    (hk : (k 1)^2 + (k 2)^2 + (k 3)^2 < (k 0)^2)
    (h0 : 0 ≤ k 0) (hE : k 0 ≤ E) (he : 0 < E) (he' : E ≤ 1) :
    (boostTime E k,boostSpace E k) ∈ thinBand E := by
  have h (i : Fin 3) : |k i.succ| ≤ k 0 := by
    apply le_of_sq_le_sq _ h0
    rw [sq_abs]
    have u := sq_nonneg (k 1)
    have v := sq_nonneg (k 2)
    have w := sq_nonneg (k 3)
    fin_cases i
    · change (k 1)^2 ≤ _
      linarith
    · change (k 2)^2 ≤ _
      linarith
    · change (k 3)^2 ≤ _
      linarith
  have h3 : |k 3| ≤ k 0 := h 2
  obtain ⟨ha,hb⟩ := boost_band he he' h3 hE
  obtain ⟨hu,hv⟩ := boost_light E k
  have e : (boostTime E k)^2 - (boostSpace E k 2)^2 = (k 0)^2 - (k 3)^2 := by
    rw [sq_sub_sq,hu,hv]
    field_simp
    ring
  refine ⟨?_,hb,(h 0).trans hE,(h 1).trans hE,?_⟩
  · change ‖boostSpace E k‖ < boostTime E k
    by_contra! h'
    have h'' := pow_le_pow_left₀ ha h' 2
    rw [spatial_sq] at h''
    apply (not_lt.mpr h'')
    change (k 1)^2 + (k 2)^2 + _ < _
    linarith
  · change boostTime E k - boostSpace E k 2 ≤ _
    rw [hv]
    nlinarith [(abs_le.mp h3).1]

theorem coneStrip_zero (μ : Measure (ℝ × Spatial)) [IsFiniteMeasure μ] :
    Tendsto (fun r => μ.real (coneStrip r)) (𝓝[>] 0) (𝓝 0) := by
  have e : (⋂ r > (0:ℝ), coneStrip r) = ∅ := by
    ext p
    simp only [Set.mem_iInter,Set.mem_empty_iff_false,iff_false]
    intro h
    have hp := (h 1 zero_lt_one).1
    have hl := (h _ (by linarith : 0 < (p.1-‖p.2‖)/2)).2
    linarith
  have h := tendsto_measure_biInter_gt (μ := μ) (s := coneStrip) (a := 0)
    (fun r _ => (coneStrip_measurable r).nullMeasurableSet)
    (fun _ _ _ h _ hp => ⟨hp.1,hp.2.trans h⟩)
    ⟨1,zero_lt_one,measure_ne_top _ _⟩
  rw [e,MeasureTheory.measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

end XuGap
