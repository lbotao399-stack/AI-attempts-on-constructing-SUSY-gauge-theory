import XuGap.MomentScale

/-!
# The tail on shrinking mass intervals

Transport the measure of each mass interval to its rest scale.
The same cover applied to the whole unresolved remainder uses
only a coarse low-energy bound. The null part is included in
this remainder at every finite step.
-/
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace XuGap
variable {μ : Measure (ℝ × Spatial)} {p q d : ℕ} {A b r C : ℝ}

theorem massRange_split (s t : ℝ) :
    massRange s univ t ⊆ massRange s (Ioi ((s/2)^2)) t ∪ massRange (s/2) univ t := by
  intro x hx
  rcases lt_or_ge ((s/2)^2) (massSquare x) with h|h
  · exact Or.inl ⟨hx.1,hx.2.1,h⟩
  exact Or.inr ⟨hx.1,h,trivial⟩

theorem MassTransport.moment (T : MassTransport μ q A r)
    (hp : p = q+2+d) (hb : 0 < b) (hr : 3*b ≤ r)
    {I : Set ℝ} (hi : MeasurableSet I) (j k : ℕ) :
    μ.real (massRange (momentScale b (j+k)) I (momentScale b j)) / momentScale b j^p ≤
    (1452*A)*((1/2:ℝ)^d)^k*
      (μ.real (massRange (momentScale b (j+k)) I (3*momentScale b (j+k))) /
      momentScale b (j+k)^p) := by
  have he := momentScale_pos hb (j+k)
  have ht : 3*momentScale b (j+k) ≤ r := by linarith [momentScale_le hb (j+k)]
  have hc := T.cover he ht hi k
  rw [momentScale_shift] at hc
  rw [← moment_ratio hp hb]
  refine div_le_div_of_nonneg_right ?_ (pow_pos (momentScale_pos hb j) p).le
  have ha : 0 ≤ A := zero_le_one.trans T.coeff
  have hm : 0 ≤ μ.real (massRange (momentScale b (j+k)) I (3*momentScale b (j+k))) :=
    measureReal_nonneg
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem MassTransport.split (T : MassTransport μ q A r)
    (hp : p = q+2+d) (hb : 0 < b) (hr : 3*b ≤ r) (j k : ℕ) :
    lowColumn μ b p j k ≤
      (1452*A)*((1/2:ℝ)^d)^k*restColumn μ b p (j+k) + lowColumn μ b p j (k+1) := by
  let t := momentScale b j
  let s := momentScale b (j+k)
  have ht : t ≤ r := by unfold t; linarith [momentScale_le hb j]
  have fin (a : ℝ) (I : Set ℝ) : μ (massRange a I t) ≠ ∞ :=
    measure_ne_top_of_subset (show massRange a I t ⊆ futureCap r from
      fun _ h => ⟨h.1.1,h.1.2.trans ht⟩) T.finite
  have h := (measure_mono (μ := μ) (massRange_split s t)).trans (measure_union_le _ _)
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin _ _,fin _ _⟩) h
  rw [ENNReal.toReal_add (fin _ _) (fin _ _)] at he
  have hu := div_le_div_of_nonneg_right he (pow_pos (momentScale_pos hb j) p).le
  rw [add_div] at hu
  unfold lowColumn
  rw [← Nat.add_assoc j k 1,momentScale_succ b (j+k)]
  exact hu.trans (add_le_add (T.moment hp hb hr measurableSet_Ioi j k) le_rfl)

theorem MassTransport.tail (T : MassTransport μ q A r)
    (hp : p = q+2+d) (hb : 0 < b) (hr : 3*b ≤ r)
    (coarse : ∀ s, 0 < s → s ≤ r → μ.real (futureCap s) ≤ C*s^p) (j k : ℕ) :
    lowColumn μ b p j k ≤ (1452*A*(C*3^p))*((1/2:ℝ)^d)^k := by
  let s := momentScale b (j+k)
  have he : 0 < s := momentScale_pos hb _
  have hu : 3*s ≤ r := by unfold s; linarith [momentScale_le hb (j+k)]
  have hf : μ (futureCap (3*s)) ≠ ∞ :=
    measure_ne_top_of_subset (show futureCap (3*s) ⊆ futureCap r from
      fun _ h => ⟨h.1,h.2.trans hu⟩) T.finite
  have ht : μ.real (massRange s univ (3*s)) / s^p ≤ C*3^p := by
    rw [div_le_iff₀ (pow_pos he _)]
    exact (measureReal_mono (show massRange s univ (3*s) ⊆ futureCap (3*s) from
      fun _ h => h.1) hf).trans
      ((coarse _ (by positivity) hu).trans_eq (by rw [mul_pow,mul_assoc]))
  have ha := T.coeff
  have hA : 0 ≤ A := zero_le_one.trans ha
  exact (T.moment hp hb hr MeasurableSet.univ j k).trans
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring))

#print axioms XuGap.massRange_split
#print axioms XuGap.MassTransport.moment
#print axioms XuGap.MassTransport.split
#print axioms XuGap.MassTransport.tail
end XuGap
