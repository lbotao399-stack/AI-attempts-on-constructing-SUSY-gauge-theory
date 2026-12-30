import RimSlice
import RimLimit

/-!
# Lower bound certified by any one of the summands
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem lower {e t : ℝ} {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ht : 0 ≤ t)
    (ha : ∀ᵐ u ∂mix e b, e < u) (n : ℕ) (h : t * b n ≤ 1) :
    (weight n).toReal * Real.exp (-1) ≤ read (mix e b) e t := by
  haveI : IsFiniteMeasure (mix e b) := ⟨by rw [mix_total e hb]; exact ENNReal.one_lt_top⟩
  have sub : part e (b n) n ≤ mix e b := Measure.le_sum (fun j => part e (b j) j) n
  haveI : IsFiniteMeasure (part e (b n) n) :=
    ⟨by rw [part_total e (hb n)]; exact lt_top_iff_ne_top.mpr (weight_finite n)⟩
  have hmem : ∀ᵐ u ∂part e (b n) n, u ∈ Ioc e (e+b n) := by
    rw [ae_iff]
    change part e (b n) n (Ioc e (e+b n))ᶜ = 0
    rw [part_apply measurableSet_Ioc.compl,compl_inter_self,measure_empty,mul_zero]
  have I := finite_read ht ha
  refine le_trans ?_ (integral_mono_measure sub (Eventually.of_forall fun _ =>
    (Real.exp_pos _).le) I)
  have L : (∫ _ : ℝ, Real.exp (-1) ∂part e (b n) n) = (weight n).toReal * Real.exp (-1) := by
    rw [integral_const,Measure.real,part_total e (hb n),smul_eq_mul]
  rw [← L]
  apply integral_mono_ae (integrable_const _) (I.mono_measure sub)
  filter_upwards [hmem] with u hu
  exact Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left
    (show u-e ≤ b n by linarith [hu.2]) ht).trans h))

#print axioms GoT.SlowEdge.lower
end GoT.SlowEdge
