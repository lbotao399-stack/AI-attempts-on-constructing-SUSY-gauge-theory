import XuGap.FinitePart

/-!
# The spacelike Wilson remainder in logarithmic radius

Use t = -log r, so the remainder eventually has a bound by C exp(-δt).
Only local integrability is required at finite t. The integral of each
local coefficient is taken before applying the common finite part.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace XuGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem FinitePart.HasValue.congr {F : FinitePart} {x y : ℝ → E} {v : E}
    (a : F.HasValue x v) (h : x =ᶠ[atTop] y) : F.HasValue y v := by
  intro l
  have e : (fun t => l (y t)) - (fun t => l (x t)) =ᶠ[atTop] (fun _ => (0:ℂ)) := by
    filter_upwards [h] with t ht
    simp only [Pi.sub_apply, ht, sub_self]
  have z := F.limit (tendsto_const_nhds.congr' e.symm)
  rw [map_sub, sub_eq_zero] at z
  exact z.trans (a l)

/-- The finite basis belongs to the local expansion in the relevant
weighted norm. No uniform bound on a coefficient c is imposed. -/
structure WilsonWord (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  n : ℕ
  c : Fin n → ℝ → ℂ
  O : Fin n → E
  R : ℝ → E
  local_c : ∀ i t, 0 ≤ t → IntervalIntegrable (c i) volume 0 t
  local_R : ∀ t, 0 ≤ t → IntervalIntegrable R volume 0 t
  measurable : AEStronglyMeasurable R (volume.restrict (Ioi 0))
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ‖R t‖ ≤ C * Real.exp (-δ * t)

variable (A : WilsonWord E) (F : FinitePart)

def WilsonWord.field (t : ℝ) : E := (∑ i, A.c i t • A.O i) + A.R t

theorem WilsonWord.integrable : IntegrableOn A.R (Ioi 0) volume := by
  obtain ⟨C, δ, hd, h⟩ := A.decay
  obtain ⟨b, hb⟩ := eventually_atTop.1 h
  let u := max 0 b
  have hu : 0 ≤ u := le_max_left _ _
  have hi : IntegrableOn A.R (Ioc 0 u) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp (A.local_R u hu)
  have hj : IntegrableOn A.R (Ioi u) volume := by
    apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) u).const_mul C).mono'
    · exact A.measurable.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hu) le_rfl)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hb t (le_trans (le_max_right 0 b) (le_of_lt ht))
  refine (integrableOn_union.mpr ⟨hi,hj⟩).mono_set ?_
  intro t ht
  rcases le_or_gt t u with h | h
  · exact Or.inl ⟨ht,h⟩
  · exact Or.inr h

theorem WilsonWord.term_local (i : Fin A.n) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => A.c i u • A.O i) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (A.local_c i t ht)).smul_const (A.O i)

theorem WilsonWord.sum_local {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => ∑ i, A.c i u • A.O i) volume 0 t := by
  have e : (fun u => ∑ i, A.c i u • A.O i) =
      (∑ i, fun u => A.c i u • A.O i) := by
    funext u
    rw [Finset.sum_apply]
  rw [e]
  exact IntervalIntegrable.sum Finset.univ (f := fun i u => A.c i u • A.O i)
    (fun i _ => A.term_local i ht)

theorem WilsonWord.field_local {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable A.field volume 0 t := (A.sum_local ht).add (A.local_R t ht)

variable [NormedSpace ℝ E] [CompleteSpace E]

def WilsonWord.integrated : E :=
  (∑ i, F.value (fun t => ∫ u in (0:ℝ)..t, A.c i u) • A.O i) +
    ∫ u in Ioi (0:ℝ), A.R u

theorem WilsonWord.integral_expansion {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0:ℝ)..t, A.field u) =
      (∑ i, (∫ u in (0:ℝ)..t, A.c i u) • A.O i) + ∫ u in (0:ℝ)..t, A.R u := by
  unfold WilsonWord.field
  rw [intervalIntegral.integral_add (A.sum_local ht) (A.local_R t ht),
    intervalIntegral.integral_finsetSum (f := fun i u => A.c i u • A.O i)
      (fun i _ => A.term_local i ht)]
  simp only [intervalIntegral.integral_smul_const]

theorem WilsonWord.radial :
    F.HasValue (fun t => ∫ u in (0:ℝ)..t, A.field u) (A.integrated F) := by
  have hR := intervalIntegral_tendsto_integral_Ioi 0 A.integrable
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  apply (F.wilson Finset.univ (fun i t => ∫ u in (0:ℝ)..t, A.c i u) A.O hR).congr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (A.integral_expansion ht).symm

end XuGap
