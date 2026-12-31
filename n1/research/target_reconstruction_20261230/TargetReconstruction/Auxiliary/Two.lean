import TargetReconstruction.Auxiliary.Limit
import TargetReconstruction.Auxiliary.Mirror
import Paper.Wilson
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! # Reflection positivity from the two integrals -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace Auxiliary

variable {N : ℕ+}

/-- The Wilson matrix is self-adjoint for every link configuration. -/
private lemma wilson_self (U : GaugeField N) : IsSelfAdjoint (hermitianWilson (seam N) U) := by
  rw [← hermitian_is]
  exact (YM.CF.Lat.frame adjointHom U (seam N)).selfadjoint

private lemma continuous_wilson_cfc {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun U : GaugeField N => cfc f (hermitianWilson (seam N) U) := by
  letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra
  exact Continuous.cfc_of_mem_nhdsSet f univ_mem (hermitian_continuous (seam N))
    wilson_self hf.continuousOn

private lemma operator_continuous (u m : ℝ) : Continuous (auxOperator (N := N) u m) := by
  have h : Continuous fun x : ℝ => u*x/2 := by fun_prop
  have ht : Continuous fun x : ℝ => Real.tanh (u*x/2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp h).div (Real.continuous_cosh.comp h) fun _ => (Real.cosh_pos _).ne'
  unfold auxOperator
  exact continuous_const.add ((continuous_const.add
    (continuous_const.mul (continuous_wilson_cfc ht))).const_smul (1/2 : ℝ))

private lemma weight_continuous (u : ℝ) : Continuous (auxWeight (N := N) u) := by
  have h : Continuous fun x : ℝ => u*x/2 := by fun_prop
  have hl : Continuous fun x : ℝ => Real.log (Real.cosh (u*x/2)) :=
    (Real.continuous_cosh.comp h).log fun _ => (Real.cosh_pos _).ne'
  unfold auxWeight
  exact Real.continuous_exp.comp
    ((continuous_re.comp (continuous_wilson_cfc hl).matrix_trace).div_const 2)

variable (β : ℝ) {c : SU2 → ℝ} (u m : ℝ)

/-- At fixed links the integrand is a linear functional. -/
private def integrand (c : SU2 → ℝ) (U : GaugeField (N*2)) : Grassmann N →ₗ[ℂ] ℂ :=
  ((wilsonWeight β c U * auxWeight u (fermionLinks U) : ℝ) : ℂ) •
    (berezin ∘ₗ LinearMap.mulLeft ℂ (gaussian (onSpin chargeConj * auxOperator u m (fermionLinks U))))

private lemma integrable_aux (hc : IsCutoff c) {X : GaugeField (N*2) → Grassmann N} (hX : Tame X) :
    Integrable (fun U => integrand β u m c U (X U)) (gaugeMeasure (N*2)) := by
  have hw : Continuous fun U : GaugeField (N*2) =>
      ((wilsonWeight β c U * auxWeight u (fermionLinks U) : ℝ) : ℂ) :=
    continuous_ofReal.comp ((wilsonFamily N β hc).continuous.mul
      ((weight_continuous u).comp links_continuous))
  let M := fun U : GaugeField (N*2) => onSpin chargeConj * auxOperator u m (fermionLinks U)
  have hM : Continuous M := continuous_const.mul ((operator_continuous u m).comp links_continuous)
  have hg : Tame fun U => gaussian (M U) :=
    tame_gaussian (M := M) fun i j =>
      ⟨(hM.matrix_elem i j).measurable, continuous_bounded (hM.matrix_elem i j)⟩
  obtain ⟨ha, C, hC⟩ := (hg.mul hX) berezin
  exact (Integrable.of_bound (μ := gaugeMeasure (N*2)) ha.aestronglyMeasurable C
    (ae_of_all _ hC)).bdd_mul hw.measurable.aestronglyMeasurable
      (ae_of_all _ (continuous_bounded hw).choose_spec)

private lemma expectation_sum {k : ℕ} (hc : IsCutoff c)
    {X : Fin k → GaugeField (N*2) → Grassmann N} (hX : ∀ i, Tame (X i)) :
    auxExpectation β c u m (fun U => ∑ i, X i U) = ∑ i, auxExpectation β c u m (X i) := by
  unfold auxExpectation
  rw [← Finset.sum_div]
  apply congrArg (· / auxIntegral (N := N) β c u m (fun _ => 1))
  change (∫ U, integrand β u m c U (∑ i, X i U) ∂gaugeMeasure (N*2)) = _
  simp only [map_sum]
  exact integral_finsetSum _ fun i _ => integrable_aux β u m hc (hX i)

private lemma expectation_smul (c : SU2 → ℝ) (z : ℂ) (X : GaugeField (N*2) → Grassmann N) :
    auxExpectation β c u m (fun U => z • X U) = z * auxExpectation β c u m X := by
  unfold auxExpectation
  rw [← mul_div_assoc]
  apply congrArg (· / auxIntegral (N := N) β c u m (fun _ => 1))
  change (∫ U, integrand β u m c U (z • X U) ∂gaugeMeasure (N*2)) = _
  simp only [map_smul, smul_eq_mul, integral_const_mul]
  rfl

private lemma past_smul {X : GaugeField (N*2) → Grassmann N} (hX : InPast X) (z : ℂ) :
    InPast fun U => z • X U where
  tame := Tame.smul (c := fun _ => z) measurable_const ⟨‖z‖, fun _ => le_rfl⟩ hX.tame
  links U U' h := congrArg (z • ·) (hX.links U U' h)
  gluino U := Subalgebra.smul_mem _ (hX.gluino U) z

private lemma past_mul {X Y : GaugeField (N*2) → Grassmann N} (hX : InPast X) (hY : InPast Y) :
    InPast fun U => X U * Y U where
  tame := Tame.mul (n := Component N) hX.tame hY.tame
  links U U' h := congrArg₂ (· * ·) (hX.links U U' h) (hY.links U U' h)
  gluino U := mul_mem (hX.gluino U) (hY.gluino U)

/-- A word in the open half eventually uses only fields of the past. -/
private lemma past_product {V : Type} {d : ℝ} {L : ℕ → ℕ+}
    {Y : ℕ → ∀ n, V → Test → GaugeField (L n*2) → Grassmann (L n)}
    (hp : PastFields d L Y) (t : ℕ) {w : Word V}
    (hc : ∀ e ∈ w, HasCompactSupport e.2) (hw : InHalf d w) :
    ∀ᶠ n in atTop, InPast (product (Y t n) w) := by
  induction w with
  | nil =>
    refine Eventually.of_forall fun n => ?_
    change InPast (N := L n) (fun _ => 1)
    exact ⟨tame_const _, fun _ _ _ => rfl, fun _ => one_mem _⟩
  | cons e w ih =>
    have h := hp t e.1 e.2 (hc e List.mem_cons_self) (hw e List.mem_cons_self)
    have ht := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    filter_upwards [h, ht] with n hn htn
    have he : product (Y t n) (e :: w) =
        fun U => Y t n e.1 e.2 U * product (Y t n) w U := by
      funext U
      exact List.prod_cons
    rw [he]
    exact past_mul hn htn

private lemma mirror_continuous : Continuous (mirrorLinks (N := N)) := by
  refine continuous_pi fun e => ?_
  unfold mirrorLinks
  split_ifs
  · exact (continuous_apply (A := fun _ => SU2) _).inv
  · exact continuous_apply _

/-- Conjugating the scalar output turns the reflected functional back into a linear one. -/
private lemma mirror_tame {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {X : GaugeField (N*2) → Grassmann N} (hX : InPast X) :
    Tame fun U => θ (X (mirrorLinks U)) := by
  intro r
  let L : Grassmann N →ₗ[ℂ] ℂ :=
    { toFun := fun x => conj (r (θ x))
      map_add' := by intro x y; rw [hθ.add, map_add, map_add]
      map_smul' := by
        intro z x
        rw [hθ.smul, map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply]
        rfl }
  obtain ⟨ha, C, hC⟩ := hX.tame L
  have eq : (fun U => r (θ (X (mirrorLinks U)))) = fun U => conj (L (X (mirrorLinks U))) :=
    funext fun _ => (starRingEnd_self_apply _).symm
  rw [eq]
  refine ⟨continuous_conj.measurable.comp (ha.comp mirror_continuous.measurable), C, fun U => ?_⟩
  exact (Complex.norm_conj _).symm.trans_le (hC (mirrorLinks U))

/-- Extract the coefficients of the quadratic form from auxiliary positivity. -/
private lemma positive_form (pos : AuxiliaryPositive) (hc : IsCutoff c) (hN : Even N.val)
    (hu : 0 ≤ u) {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {k : ℕ} (z : Fin k → ℂ) {X : Fin k → GaugeField (N*2) → Grassmann N}
    (hX : ∀ i, InPast (X i)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, conj (z i) * z j *
      auxExpectation β c u m (fun U => θ (X i (mirrorLinks U)) * X j U) = r := by
  obtain ⟨r, hr, he⟩ := pos N β c u m hN hc hu θ hθ k
    (fun i U => z i • X i U) (fun i => past_smul (hX i) _)
  let A := fun i j U => θ (X i (mirrorLinks U)) * X j U
  let B := fun i j U => (conj (z i) * z j) • A i j U
  have hA : ∀ i j, Tame (A i j) := fun i j =>
    Tame.mul (n := Component N) (mirror_tame hθ (hX i)) (hX j).tame
  have hB : ∀ i j, Tame (B i j) := fun i j =>
    Tame.smul (c := fun _ => conj (z i) * z j) measurable_const
      ⟨‖conj (z i) * z j‖, fun _ => le_rfl⟩ (hA i j)
  have hsum : auxExpectation β c u m (fun U => ∑ i, ∑ j, B i j U) = r := by
    refine Eq.trans (congrArg (auxExpectation β c u m) ?_) he
    funext U
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (conj (z i) * z j) • (θ (X i (mirrorLinks U)) * X j U) =
      θ (z i • X i (mirrorLinks U)) * (z j • X j U)
    rw [hθ.smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  refine ⟨r, hr, Eq.trans ?_ hsum⟩
  rw [expectation_sum β u m hc (X := fun i U => ∑ j, B i j U)
    (fun i => Tame.sum _ (hB i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expectation_sum β u m hc (hB i)]
  exact Finset.sum_congr rfl fun j _ => (expectation_smul β u m c _ (A i j)).symm

/-- An entrywise bound controls the error in every finite quadratic form. -/
private lemma form_bound {k : ℕ} (z : Fin k → ℂ) {A B : Fin k → Fin k → ℂ} {δ : ℝ}
    (h : ∀ i j, ‖A i j - B i j‖ ≤ δ) :
    ‖(∑ i, ∑ j, conj (z i) * z j * A i j) - ∑ i, ∑ j, conj (z i) * z j * B i j‖ ≤
      (∑ i, ‖z i‖)^2 * δ := by
  rw [sq, Finset.sum_mul_sum]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end Auxiliary
open Auxiliary

/-- The comparison transfers auxiliary positivity to the cutoff limit. -/
theorem positiveFromTwo : PositiveFromTwo := by
  intro pos V _ _ o d c β N F S β' u m Y hd hc hN hu hS hp hcomp
  refine positiveFromApproximate V o d (fun n => (F n).value d (β n) c) S hd hS ?_
  intro k z w w' hw hr ε hε
  obtain ⟨δ, hδ, hclose⟩ := hcomp k w w' hw hr
  have hlim : Tendsto (fun t => (∑ i, ‖z i‖)^2 * δ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul ((∑ i, ‖z i‖)^2)
  obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hwords : ∀ᶠ n in atTop, ∀ i, InPast (product (Y t n) (w i)) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨⟨_, _, hcompact, _⟩, hhalf⟩ := hw i
    exact past_product hp t hcompact hhalf
  apply Eventually.frequently
  filter_upwards [hN, hu t, hwords, hclose t] with n hn hun hX hest
  obtain ⟨θ, hθ⟩ := exists_mirror (N n)
  obtain ⟨r, hr0, he⟩ := positive_form (β' t n) (u t n) (m t n) pos hc hn hun hθ z hX
  refine ⟨r, hr0, ?_⟩
  rw [← he]
  exact (form_bound z (hest θ hθ)).trans (le_of_lt ht)

end
end TargetReconstruction
