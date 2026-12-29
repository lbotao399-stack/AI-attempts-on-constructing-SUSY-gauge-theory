import MovingTuple

/-! Sum a joint cell exactly once without ordering its labels.
Only equality between two assigned outputs will enter the Borel test. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

open scoped Matrix.L2OpNorm
variable {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Config n)

variable {τ : Type*} [DecidableEq τ]

theorem fiber_average {ι : Type*} (s : Finset ι) (t : Finset τ) (b : ι → τ)
    (f : ι → ℂ) (hb : ∀ i ∈ s, b i ∈ t) :
    (∑ j ∈ t, ‖∑ i ∈ s with b i = j, f i‖) =
    ∑ k ∈ s, ‖∑ i ∈ s with b i = b k, f i‖ /
      (∑ i ∈ s, if b i = b k then (1:ℝ) else 0) := by
  rw [← sum_fiberwise_of_maps_to hb]
  apply sum_congr rfl
  intro j _
  have e : (∑ i ∈ s, if b i = j then (1:ℝ) else 0) =
      ((s.filter fun i => b i = j).card:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  let a := s.filter fun i => b i = j
  have he (k) (hk : k ∈ a) : b k = j := (mem_filter.mp hk).2
  trans ∑ _ ∈ a, ‖∑ i ∈ a, f i‖ / (a.card:ℝ)
  · change ‖∑ i ∈ a, f i‖ = _
    by_cases h : a.Nonempty
    · have hh : (a.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
      rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hh]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  · refine sum_congr rfl (fun k hk => ?_)
    rw [he k hk,e]

theorem measurable_real_tuple (hd : Measurable (fun ω => overlap (g ω)))
    (d : ℕ) (F : Ω → (Fin d → ℝ) → ℝ)
    (hF : ∀ w : Ω → Fin d → ℝ, (∀ i, Measurable fun ω => w ω i) →
      Measurable fun ω => F ω (w ω)) :
    Measurable (fun ω => ∑ w ∈ Fintype.piFinset (fun _ : Fin d => heights (g ω)), F ω w) := by
  have hm := measurable_tuple g hd d (fun ω w => (F ω w:ℂ))
    (fun w hw => (hF w hw).complex_ofReal)
  simpa only [Function.comp_def,← Complex.ofReal_sum,Complex.ofReal_re] using
    Complex.measurable_re.comp hm

#print axioms XuGap.MovingObserver.fiber_average
#print axioms XuGap.MovingObserver.measurable_real_tuple

end XuGap.MovingObserver
