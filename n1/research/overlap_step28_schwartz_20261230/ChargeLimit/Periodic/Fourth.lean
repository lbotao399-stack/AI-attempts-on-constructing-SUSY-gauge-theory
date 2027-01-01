import ChargeLimit.Periodic.Log

/-! Odd powers disappear in the symmetric real reading. The fourth-order price grows linearly in the log bound. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {f : ℂ → ℂ} {R M : ℝ} {z : ℂ}

def Fourth (E : ℝ → ℝ) (R K : ℝ) : Prop :=
  ∃ a : ℝ, ∀ t : ℝ, |t| < R → |(E t + E (-t)) / 2 - t^2 * a| ≤ K * t^4

lemma symmetric {g : ℂ → ℂ} {t : ℝ} (hg : DiskJet.Region g 1 R M)
    (h0 : g 0 = 0) (ht : |t| < R) :
    |((g t).re + (g (-t : ℝ)).re) / 2 - t^2 * (DiskJet.coefficient g 2).re| ≤
      (M * (2/R)^4) * t^4 := by
  let P (w : ℂ) := w * DiskJet.coefficient g 1 + w^2 * DiskJet.coefficient g 2 + w^3 * DiskJet.coefficient g 3
  have h (u : ℝ) (hu : |u| < R) :
      ‖g u - P u‖ ≤ M * (2/R)^4 * u^4 := by
    have he := hg.taylor 4 (z:=u) (by simpa using hu)
    have hc : DiskJet.coefficient g 0 = 0 := h0
    simpa only [P,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,hc,mul_zero,
      zero_add,pow_one,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      show |u|^4 = u^4 by rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,pow_mul],mul_assoc] using he
  have hp : P t + P (-t : ℝ) = ((2:ℝ) * t^2:ℝ) * DiskJet.coefficient g 2 := by
    dsimp [P]
    push_cast
    ring
  have hh := (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    (add_le_add (h t ht) (h (-t) (by rwa [abs_neg]))))
  rw [sub_add_sub_comm,hp,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    show (-t)^4 = t^4 by ring] at hh
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh]

theorem SafeDisk.fourth (h : SafeDisk f R M) :
    Fourth (fun t => Real.log ‖f t‖) (R/2) ((2*M) * (2/(R/2))^4) := by
  obtain ⟨g,h0,hg,he⟩ := h.control
  refine ⟨(DiskJet.coefficient g 2).re,fun t ht => ?_⟩
  have ha : |t| < R := ht.trans (half_lt_self h.radius)
  have hh := symmetric hg h0 ht
  rwa [he _ (by simpa using ha : (t:ℂ) ∈ ball 0 R),
    he _ (by simpa using ha : ((-t:ℝ):ℂ) ∈ ball 0 R)] at hh

end ChargeLimit.VectorLoop.WindowBound
