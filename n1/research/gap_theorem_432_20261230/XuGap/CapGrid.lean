import XuGap.CapTurn

/-!
# Disjoint transverse rotations at fixed lower energy
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def highBand (E d : ℝ) := thinBand E ∩ {p | d ≤ p.1}

def lowBand (E d : ℝ) := thinBand E ∩ {p | p.1 < d}

def turnSet (u v : ℝ) (S : Set (ℝ × Spatial)) :=
  (fun p : ℝ × Spatial => (p.1,(capTurn u v).symm p.2)) ⁻¹' S

theorem highBand_measurable (E d : ℝ) : MeasurableSet (highBand E d) :=
  (thinBand_measurable E).inter (isClosed_le continuous_const continuous_fst).measurableSet

theorem lowBand_measurable (E d : ℝ) : MeasurableSet (lowBand E d) :=
  (thinBand_measurable E).inter (isOpen_lt continuous_fst continuous_const).measurableSet

theorem turnSet_measurable (u v : ℝ) {S : Set (ℝ × Spatial)} (hs : MeasurableSet S) :
    MeasurableSet (turnSet u v S) :=
  hs.preimage (continuous_fst.prodMk ((capTurn u v).symm.continuous.comp continuous_snd)).measurable

variable {E d u v δ : ℝ} {p : ℝ × Spatial}

theorem turnSet_strip (h : p ∈ turnSet u v (highBand E d)) : p ∈ coneStrip (2*E^2) := by
  have hs := thin_strip (p := (p.1,(capTurn u v).symm p.2)) h.1
  simpa only [coneStrip,Set.mem_setOf_eq,LinearIsometryEquiv.norm_map] using hs

theorem turnSet_center (he : 0 < E) (he' : E ≤ 1) (huv : u^2 + v^2 ≤ 1)
    (h : p ∈ turnSet u v (highBand E d)) :
    d ≤ p.1 ∧ |p.2 0 - p.1 * u| ≤ 3*E ∧ |p.2 1 - p.1 * v| ≤ 3*E := by
  have hs := thin_radius (p := (p.1,(capTurn u v).symm p.2)) he he' h.1
  change ‖(capTurn u v).symm p.2 - p.1 • pole‖ ≤ 3*E at hs
  rw [← (capTurn u v).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,map_smul,
    capTurn_axis huv] at hs
  exact ⟨h.2, (spatial_abs _ 0).trans hs, (spatial_abs _ 1).trans hs⟩

def capStep (E d : ℝ) (i : ℕ) := (i : ℝ) * (8*E/d)

abbrev CapIndex (E d δ : ℝ) := Fin ⌈δ*d/(8*E)⌉₊

theorem capStep_range (he : 0 < E) (hd : 0 < d) (i : CapIndex E d δ) :
    0 ≤ capStep E d i ∧ capStep E d i < δ := by
  unfold capStep
  have h := (lt_div_iff₀ (by positivity : 0 < 8*E)).mp (Nat.lt_ceil.mp i.isLt)
  rw [← mul_div_assoc]
  exact ⟨by positivity,(div_lt_iff₀ hd).mpr h⟩

theorem capStep_disk (he : 0 < E) (hd : 0 < d) (hδ : δ ≤ 1/2) (i j : CapIndex E d δ) :
    capStep E d i ^ 2 + capStep E d j ^ 2 ≤ 1 := by
  obtain ⟨hi,hi'⟩ := capStep_range he hd i
  obtain ⟨hj,hj'⟩ := capStep_range he hd j
  nlinarith [pow_le_pow_left₀ hi (hi'.le.trans hδ) 2,pow_le_pow_left₀ hj (hj'.le.trans hδ) 2]

theorem capStep_eq (he : 0 < E) (hd : 0 < d) {t x : ℝ} (ht : d ≤ t) {i j : ℕ}
    (hi : |x - t * capStep E d i| ≤ 3*E) (hj : |x - t * capStep E d j| ≤ 3*E) :
    i = j := by
  have h (a b : ℕ) (hab : a < b) : 8*E ≤ t * capStep E d b - t * capStep E d a := by
    have hw : (a:ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hv := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 8*E/d)
    have ht' := mul_le_mul_of_nonneg_left hv (hd.le.trans ht)
    have hh := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 8*E/d)
    rw [mul_div_cancel₀ _ hd.ne'] at hh
    unfold capStep
    linarith
  rw [abs_le] at hi hj
  rcases lt_trichotomy i j with h' | h' | h'
  · linarith [h i j h']
  · exact h'
  · linarith [h j i h']

end XuGap
