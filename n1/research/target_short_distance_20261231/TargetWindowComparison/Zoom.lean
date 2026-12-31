import TargetShortDistance.Linear
import TargetShortDistance.Sampling

/-! The exact Jacobian for dilated ordered test products. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ}

theorem dimension (m : ℕ) : Module.finrank ℝ (Fin m → Space) = 4*m := by
  simp only [Module.finrank_pi_fintype,Space,finrank_euclideanSpace,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_comm _ _

def zoom (G : Points V) (s : Scales) (n : ℕ) (v : Fin m → V) (x : Fin m → Space) : ℂ :=
  ((s.r n ^ (4*m) : ℝ) : ℂ) * G m (s.r n • x) v

theorem zoom_value (G : Points V) (s : Scales) (n : ℕ) (v : Fin m → V) (f : Fin m → Test) :
    value G (word v (tests s n f)) =
      ∫ x, (∏ i, f i (x i)) * zoom G s n v x := by
  rw [value_word]
  let K := kernel G (tests s n f) v
  have e : ∫ x, K (s.r n • x) =
      (s.r n ^ (4*m))⁻¹ • ∫ x, K x := by
    rw [Measure.integral_comp_smul_of_nonneg volume K (s.r n) (hR := (s.pos n).le),
      dimension]
  have a := congrArg (fun z : ℂ => (s.r n ^ (4*m)) • z) e
  rw [smul_inv_smul₀ (pow_ne_zero _ (s.pos n).ne'),← integral_smul] at a
  refine a.symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [K,kernel,tests,Pi.smul_apply,packed,zoom,Complex.real_smul]
  ring

theorem zoom_samples (G : Points V) (s : Scales) (n : ℕ)
    (v : Fin m → V) (p : ℕ) (z : Fin m → Space) :
    value G (word v (tests s n (fun i => testAt p (z i)))) =
      sample p z (zoom G s n v) := by
  rw [zoom_value,sample]
  simp only [density,testAt_apply,Complex.ofReal_prod]

theorem zoom_near (h : Away G) (s : Scales) (n : ℕ) (v : Fin m → V)
    {z : Fin m → Space} (hz : ∀ x ∈ Metric.closedBall z (1/4), Function.Injective x) :
    Near z (zoom G s n v) := by
  apply continuousOn_const.mul
  refine (h m v).comp (continuous_const_smul _).continuousOn ?_
  intro x hx i k e
  exact hz x hx ((smul_right_injective _ (s.pos n).ne') e)

end
end TargetReconstruction.ShortTest
