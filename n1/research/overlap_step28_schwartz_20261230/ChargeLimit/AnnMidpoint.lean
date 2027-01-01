import ChargeLimit.AnnLocal

/-! An absolute bound on all AP midpoint errors combined. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}
open Propagator (label momentum)
variable {N : ℕ+} {k l : Lattice N}

lemma local_error (i j : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {k : Lattice N} {x : Space}, x ∈ cell k →
      |lead i j (index k) - clipped N i j x| ≤ C * (1/‖index k‖^5) := by
  obtain ⟨L,hL,he⟩ := lip i j
  refine ⟨32 * (L+96),by positivity,?_⟩
  intro N k x hx
  rcases le_total 2 ‖index k‖ with hr|hr
  · refine (far_error hL he hx hr).trans ?_
    gcongr
    linarith
  have hp : 0 < ‖index k‖ := zero_lt_one.trans_le (range k).1
  refine (abs_sub _ _).trans ((add_le_add (bounded (range k).1 _ _) (clip_bound _ _ _ _)).trans ?_)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ hp.le hr 5]

lemma clip_int (N : ℕ+) (i j : Fin 4) : Integrable (clipped N i j) :=
  (lead_int _ _ _).integrable_indicator (meas _)

lemma midpoint (i j : Fin 4) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ+,
    |(∑ k : Lattice N, lead i j (index k)) - ∫ x in boxes N, clipped N i j x| ≤ C := by
  obtain ⟨C,hC,he⟩ := local_error i j
  refine ⟨C*(96*Real.pi^2),by positivity,fun N => ?_⟩
  rw [boxes,integral_iUnion_fintype cell_meas (disjoint N)
    (fun k => (clip_int N i j).integrableOn),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (fifth N) hC.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hv : volume (cell k) < ⊤ := by rw [unit_volume]; simp
  have hc : IntegrableOn (fun _ => lead i j (index k)) (cell k) := integrableOn_const hv.ne
  have hh := norm_setIntegral_le_of_norm_le_const (f:=fun x => lead i j (index k) - clipped N i j x)
    hv (C:=C * (1/‖index k‖^5)) (fun x h => by rw [Real.norm_eq_abs]; exact he h)
  simpa only [integral_sub hc (clip_int N i j).integrableOn,setIntegral_const,Real.norm_eq_abs,
    Measure.real,unit_volume,ENNReal.toReal_one,one_smul,mul_one] using hh

end ChargeLimit.Annulus
