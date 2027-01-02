import Paper.PairTrace
import Paper.SupportCost

/-! # The susceptibility as an integral of a massless trace and a singular term

The numerator is an exterior polynomial. This proves integrability
of the trace multiplied by the massless vacuum without assuming a
bound on the inverse. The additional term is nonnegative. -/

namespace Paper.PairFlip
open Matrix MeasureTheory Filter Paper.Occupied
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+}

/-- The measured trace is continuous on the entire regular set. The
vacuum multiplying it in the integral may still vanish there. -/
theorem trace_continuous (cut : Lattice N) {m : ℝ} (h : 0 < m) :
    ContinuousOn (fun U : GaugeField N =>
      trace (star (Paper.massive cut U m) * Paper.massive cut U m)⁻¹) {U | Regular U} := by
  have c : ContinuousOn (fun U => Paper.massive cut U m) {U | Regular U} :=
    continuousOn_const.add (ContinuousOn.const_smul (overlap_continuous cut) (1-m))
  intro U r
  have p := massive_det cut U r h
  have a : (star (Paper.massive cut U m)*Paper.massive cut U m).det ≠ 0 := by
    rw [det_mul,Matrix.star_eq_conjTranspose,det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.mpr p) p
  apply continuous_id.matrix_trace.continuousAt.comp_continuousWithinAt
  apply (continuousAt_matrix_inv _ _).comp_continuousWithinAt
  · exact (c.star.mul c) U r
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ a

section
variable (w : GaugeField (N*2) → ℝ) (hw : Measurable w)
    (b : ∃ C, ∀ U, ‖w U‖ ≤ C)
    (r : ∀ U, w U ≠ 0 → Regular (fermionLinks U))
include hw b r

theorem trace_integrable {m : ℝ} (h : 0 < m) :
    let f := fun U => (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
    let D := fun U => Paper.massive (opposite N) (fermionLinks U) m
    Integrable (fun U => w U * (f U * ((trace (star (D U) * D U)⁻¹).re - 12*N.val^4)))
        (gaugeMeasure (N*2)) := by
  intro f D
  let F := fun U => trace (star (D U) * D U)⁻¹
  let E := {U : GaugeField (N*2) | Regular (fermionLinks U)}
  have c : ContinuousOn F E :=
    (trace_continuous (opposite N) h).comp links_continuous.continuousOn fun _ k => k
  obtain ⟨g,K,j⟩ := mask_measurable c
  have y : Integrable (fun U => w U*f U) (gaugeMeasure (N*2)) := by
    apply (masked_vacuum_integrable w hw b r).re.congr
    exact ae_of_all _ fun U => by simp [f]
  have z := y.mul_bdd (g:=fun U => (E.indicator F U).re) (c:=K)
    (Complex.continuous_re.measurable.comp g).aestronglyMeasurable (ae_of_all _ fun U =>
      (Complex.abs_re_le_norm _).trans (j U))
  apply (z.sub (y.mul_const (12*N.val^4))).congr
  refine ae_of_all _ fun U => ?_
  by_cases a : w U = 0
  · simp [a]
  have t : U ∈ E := r U a
  simp only [Set.indicator_of_mem t,Pi.sub_apply,F,mul_sub,mul_assoc]

theorem reading_integrable (x y : Lattice N) :
    Integrable (fun U => w U *
      (reading (opposite N) (fermionLinks U) (positions x y) (trivialField (N*2))).re)
      (gaugeMeasure (N*2)) := by
  let X := (List.ofFn fun j =>
    latticeField ((positions x y) j).1 (trivialField (N*2)) (.bilinear ((positions x y) j).2)).prod
  apply ((masked_integrable w hw b r (tame_const X)).div_const (massIntegral N)).re.congr
  refine ae_of_all _ fun U => ?_
  simp [reading,X,mul_div_assoc]

end

/-- Sum the ordered bilinears after multiplying by the weight. -/
theorem integral_rows (w : GaugeField (N*2) → ℝ) (hw : Measurable w)
    (b : ∃ C, ∀ U, ‖w U‖ ≤ C) (r : ∀ U, w U ≠ 0 → Regular (fermionLinks U)) :
    let F := fun x y U => w U *
      (reading (opposite N) (fermionLinks U) (positions x y) U).re
    Integrable (fun U => ∑ x, ∑ y, F x y U) (gaugeMeasure (N*2)) ∧
      (∫ U, ∑ x, ∑ y, F x y U ∂gaugeMeasure (N*2)) =
        ∑ x, ∑ y, ∫ U, F x y U ∂gaugeMeasure (N*2) := by
  intro F
  have a (x y) : Integrable (F x y) (gaugeMeasure (N*2)) := reading_integrable w hw b r x y
  have d (x) : Integrable (fun U => ∑ y, F x y U) (gaugeMeasure (N*2)) :=
    integrable_finsetSum _ fun y _ => a x y
  refine ⟨integrable_finsetSum _ fun x _ => d x,?_⟩
  rw [integral_finsetSum _ fun x _ => d x]
  simp_rw [integral_finsetSum _ (fun y _ => a _ y)]

/-- Regularity and normalization of the sharp law. -/
theorem sharp_weight (N : ℕ+) (F : GaugeField (N*2) → ℝ) (a : Continuous F)
    {t : ℝ} (p : 0 < t) (u : t ≤ 1/1000) :
    let w := (hardSet (N*2) t).indicator (fun U => Real.exp (-F U))
    let f := fun U => (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
    Measurable w ∧ (∃ C, ∀ U, ‖w U‖ ≤ C) ∧ (∀ U, 0 ≤ w U) ∧
      (∀ U, w U ≠ 0 → Regular (fermionLinks U)) ∧
      0 < ∫ U, w U*f U ∂gaugeMeasure (N*2) := by
  intro w f
  obtain ⟨hw,b,n,e,s⟩ := hard_data _ (hard_closed _ t) (hard_neighborhood _ p) F a
  have r : ∀ U, w U ≠ 0 → Regular (fermionLinks U) := by
    intro U z x i j ij
    have l := loop_size U ((hard_condition U t).mp ((s U).mp z)) x ij
    have g := adjoint_near (plaquette (fermionLinks U) x i j)
    change _ ≤ 2*size _ at g
    linarith only [l,g,u]
  refine ⟨hw,b,n,r,?_⟩
  have v := (Complex.lt_def.mp (masked_positive w hw b r n e)).1
  refine lt_of_lt_of_eq v ?_
  refine (integral_re (masked_vacuum_integrable w hw b r)).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change ((w U : ℂ) * _).re = _
  simp [f]

/-- The zero set inside the domain where the Wilson sign is continuous. -/
theorem singular_measurable (N : ℕ+) :
    MeasurableSet {U : GaugeField (N*2) | Regular (fermionLinks U) ∧
      (overlap (opposite N) (fermionLinks U)).det = 0} := by
  let E := {U : GaugeField (N*2) | Regular (fermionLinks U)}
  let d := fun U => (overlap (opposite N) (fermionLinks U)).det
  have c : ContinuousOn d E := by
    have h := (overlap_continuous (opposite N)).comp (s:=E)
      links_continuous.continuousOn fun _ r => r
    intro U p
    exact continuous_id.matrix_det.continuousAt.comp_continuousWithinAt (h U p)
  have m : MeasurableSet E := (regular_closed.preimage links_continuous).measurableSet
  have g := m.inter (measurableSet_eq_fun (mask_measurable c).1 (measurable_const (a:=(0:ℂ))))
  convert g using 1
  ext U
  by_cases r : U ∈ E
  · exact and_congr_right fun x => by simp [d,x]
  exact iff_of_false (fun x => r x.1) (fun x => r x.1)

/-- Exact splitting of the integrated numerator. The full trace term
is integrable although the massless inverse need not be bounded.
The additional singular term has its original, undivided weight. -/
theorem split_pair (w : GaugeField (N*2) → ℝ) (hw : Measurable w)
    (b : ∃ C, ∀ U, ‖w U‖ ≤ C) (r : ∀ U, w U ≠ 0 → Regular (fermionLinks U))
    (p : ∀ U, 0 ≤ w U) :
    let D := fun U => overlap (opposite N) (fermionLinks U)
    let S := {U | Regular (fermionLinks U) ∧ (D U).det = 0}
    let f := fun U => (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
    let T := fun U => w U * f U * (trace (star (propagator (D U))*propagator (D U))).re
    let F := fun x y U => w U *
      (reading (opposite N) (fermionLinks U) (positions x y) U).re
    let R := ∫ U in S, ∑ x, ∑ y, F x y U ∂gaugeMeasure (N*2)
    Integrable T (gaugeMeasure (N*2)) ∧ 0 ≤ R ∧
      (∑ x, ∑ y, ∫ U, F x y U ∂gaugeMeasure (N*2)) =
        (∫ U, T U ∂gaugeMeasure (N*2)) + R := by
  classical
  intro D S f T F R
  have ms : MeasurableSet S := singular_measurable N
  obtain ⟨i,j⟩ := integral_rows w hw b r
  have e : T = Sᶜ.indicator (fun U => ∑ x, ∑ y, F x y U) := by
    funext U
    by_cases z : w U = 0
    · rw [Set.indicator_apply]
      split <;> simp [z,F,T]
    have h := r U z
    by_cases n : (D U).det = 0
    · have v := gluino_sq (opposite N) _ h 0
      rw [massless,n] at v
      rw [Set.indicator_of_notMem (show U ∉ Sᶜ from fun q => q ⟨h,n⟩)]
      simp [T,f,eq_zero_of_pow_eq_zero v]
    have a := congrArg Complex.re (pair_sum (opposite N) _ h n)
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero] at a
    rw [Set.indicator_of_mem (show U ∈ Sᶜ from fun q => n q.2)]
    simp only [F,← Finset.mul_sum,T,mul_assoc]
    exact congrArg (w U * ·) a.symm
  rw [e]
  refine ⟨i.indicator ms.compl,setIntegral_nonneg ms ?_,?_⟩
  · intro U m
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (p U) (Complex.le_def.mp (weight (opposite N) _ m.1 _ (separate x y) _)).1
  rw [integral_indicator ms.compl,add_comm]
  exact j.symm.trans (integral_add_compl ms i).symm

/-- Recover the two-bilinear expectation with its original denominator.
The unit-mass orientation cancels in the quotient. -/
theorem pair_value (x y : Lattice N) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    (expectation β c (fun U => latticeField x U (.bilinear true) *
      latticeField y U (.bilinear false))).re =
    (∫ U, wilsonWeight β c U *
      (reading (opposite N) (fermionLinks U) (positions x y) U).re ∂gaugeMeasure (N*2)) /
      (∫ U, vacuumDensity β c U ∂gaugeMeasure (N*2)) := by
  let w := wilsonFamily N β hc
  let X := fun U => latticeField x U (.bilinear true) * latticeField y U (.bilinear false)
  have a : functional w (opposite N) 0 0 (fun _ => 1) =
      ((∫ U, vacuumDensity β c U ∂gaugeMeasure (N*2) : ℝ) : ℂ) := by
    rw [functional,← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    rw [mul_one,vacuum_real β hc]
    rfl
  have h : Integrable (fun U => integrand (opposite N) w X U / massIntegral N)
      (gaugeMeasure (N*2)) :=
    (integrand_integrable _ _ (tame_const (X (trivialField (N*2))))).div_const _
  rw [expectation,partition_function β hc,a,div_mul_eq_div_div_swap,Complex.div_ofReal_re]
  congr 1
  rw [latticeIntegral,← integral_div]
  refine (integral_re h).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change (integrand (opposite N) w X U / massIntegral N).re = _
  simp only [reading,positions,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,
    mul_one,integrand,X,mul_div_assoc,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero]
  rfl

end
end Paper.PairFlip
