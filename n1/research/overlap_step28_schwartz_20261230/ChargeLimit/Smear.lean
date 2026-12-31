import ChargeLimit.Translations

/-! Schwartz smearing in the strong sense, with values in the
bicommutant and continuous for its operator norm. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral.Rep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (R : Rep H)

lemma integrable (f : Test) (v : H) : Integrable fun x => f x • R.U x v :=
  (f.integrable.norm.mul_const ‖v‖).mono' (f.continuous.smul (R.cont v)).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [norm_smul,LinearIsometryEquiv.norm_map])

def action (f : Test) : H →ₗ[ℂ] H where
  toFun v := ∫ x, f x • R.U x v
  map_add' u v := by
    simp only [map_add,smul_add]
    exact integral_add (R.integrable f u) (R.integrable f v)
  map_smul' a v := by
    simp only [map_smul,RingHom.id_apply,smul_comm _ a,integral_smul]

lemma action_bound (f : Test) (v : H) :
    ‖R.action f v‖ ≤ (∫ x, ‖f x‖) * ‖v‖ := by
  change ‖∫ x, f x • R.U x v‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul,LinearIsometryEquiv.norm_map,integral_mul_const,le_refl]

def smear (f : Test) : H →L[ℂ] H :=
  (R.action f).mkContinuous _ (R.action_bound f)

lemma smear_apply (f : Test) (v : H) : R.smear f v = ∫ x, f x • R.U x v := rfl

lemma smear_bound (f : Test) : ‖R.smear f‖ ≤ ‖f.toLp 1 volume‖ := by
  rw [SchwartzMap.norm_toLp_one]
  exact ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
    (R.action_bound f)

variable [CompleteSpace H]

lemma smear_comm {b : H →L[ℂ] H} (hb : b ∈ R.commutant) (f : Test) :
    b * R.smear f = R.smear f * b := by
  ext v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,smear_apply,smear_apply,
    ← b.integral_comp_comm (R.integrable f v)]
  refine integral_congr_ae <| Eventually.of_forall fun x => ?_
  simp only [map_smul]
  exact congrArg (fun w => f x • w) (congrArg (fun c : H →L[ℂ] H => c v)
    (R.mem_commutant.mp hb x).symm)

def smoothed (f : Test) : R.algebra :=
  ⟨R.smear f,R.mem_algebra.mpr fun _ hb => R.smear_comm hb f⟩

def A : Test →L[ℂ] R.algebra :=
  SchwartzMap.mkCLMtoNormedSpace R.smoothed
    (by
      intro f g
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro v
      change (∫ x, (f x + g x) • R.U x v) = (∫ x, f x • R.U x v) + ∫ x, g x • R.U x v
      simp_rw [add_smul]
      exact integral_add (R.integrable f v) (R.integrable g v))
    (by
      intro a f
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro v
      change (∫ x, (a • f x) • R.U x v) = a • ∫ x, f x • R.U x v
      simp_rw [smul_assoc,integral_smul])
    (by
      obtain ⟨k,C,hC,h⟩ := SchwartzMap.norm_toLp_le_seminorm ℂ ℂ 1 (volume : Measure X)
      exact ⟨Finset.Iic (k,0),C,hC,fun f => (R.smear_bound f).trans (h f)⟩)

lemma A_apply (f : Test) (v : H) : (R.A f).val v = ∫ x, f x • R.U x v := rfl

lemma translate (a : X) (f : Test) : R.A (shiftBy a f) = R.unitary a * R.A f := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change (∫ x, f (x-a) • R.U x v) = R.op a (∫ x, f x • R.U x v)
  rw [← integral_add_left_eq_self (fun x => f (x-a) • R.U x v) a,
    ← (R.op a).integral_comp_comm (R.integrable f v)]
  simp only [add_sub_cancel_left,R.add,map_smul,op_apply]

end ChargeLimit.Spectral.Rep
