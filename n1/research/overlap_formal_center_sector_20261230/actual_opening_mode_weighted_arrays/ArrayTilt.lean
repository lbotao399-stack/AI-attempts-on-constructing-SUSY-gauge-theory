import Payment

/-! Finite mode budgets under the actual product Haar measure. -/
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 160000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat Actual1655 Actual1655.Transport
open MeasureTheory Gauge1655 Moment1655 Opening1655
open scoped Polynomial
namespace Array1655

variable {ι : Type} {N : Side}

/-- Ties contribute at their upper cumulative endpoint. -/
theorem prefix_cap (s : Finset ι) (x : ι → ℝ)
    (nn : ∀ i ∈ s, 0 ≤ x i) (M : ℝ) (mp : 0 ≤ M) :
    (∑ i ∈ s, if (∑ j ∈ s with x i ≤ x j, x j) ≤ M then x i else 0) ≤ M := by
  let A := s.filter fun i => (∑ j ∈ s with x i ≤ x j, x j) ≤ M
  rw [← Finset.sum_filter]
  change (∑ i ∈ A, x i) ≤ M
  by_cases ne : A.Nonempty
  · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image A x ne
    have h := (Finset.mem_filter.mp hi).2
    apply le_trans _ h
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hmin j hj⟩
    · exact fun j hj _ => nn j (Finset.mem_filter.mp hj).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty]
    exact mp

/-- The local competitor count includes the hard masses only above
one quarter of the anchor. Hilbert-Schmidt leakage is paid once. -/
theorem wide_charge (s : Finset ι) (x y err : ι → ℝ) (anchor : ℝ)
    (yn : ∀ i ∈ s, 0 ≤ y i) (en : ∀ i ∈ s, 0 ≤ err i)
    (transfer : ∀ i ∈ s, x i ≤ 2*y i + 2*err i) :
    (∑ i ∈ s with anchor ≤ x i, x i) ≤
      2*(∑ i ∈ s with anchor/4 ≤ y i, y i) + 4*∑ i ∈ s, err i := by
  rw [Finset.sum_filter,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have a := yn i hi
  have b := en i hi
  have c := transfer i hi
  split_ifs <;> linarith

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]

theorem finite_links (N : Side) : IsFiniteMeasure (linkHaar N) := by
  unfold linkHaar
  infer_instance

/-- A continuum of independent translations in the bare product group.
The function is expressed in endpoint coordinates. It may depend on
the preimage as well as on the entire endpoint field. -/
theorem shift_integral (L : Ω → Bkg N) (f : Ω → Bkg N → ℝ)
    (fi : Integrable (fun z : Bkg N × Ω => f z.2 z.1) ((linkHaar N).prod ν))
    (gi : Integrable (fun z : Bkg N × Ω => f z.2 (L z.2 * z.1)) ((linkHaar N).prod ν)) :
    (∫ U, ∫ h, f h (L h * U) ∂ν ∂linkHaar N) =
      ∫ U, ∫ h, f h U ∂ν ∂linkHaar N := by
  letI : SFinite (linkHaar N) := by unfold linkHaar; infer_instance
  rw [integral_integral_swap (f := fun U h => f h (L h * U)) gi,
      integral_integral_swap (f := fun U h => f h U) fi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun h => (shift_preserves (L h)).integral_comp
    (MeasurableEquiv.mulLeft (L h)).measurableEmbedding (f h)

variable (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b) (e : Spectral.Order N)
    (n : ℕ) (even : N.val = 2*n) (ha : 0 < a)
    (Z : ℂ[X]) (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)

include even ha vac in
/-- The input is a sum of mode-weighted events on link orbits.
The endpoint cap is a sum of vacuum and low deletion on the same field. -/
theorem tilt (s : Finset ι) (L : ι → Ω → Bkg N) (f : ι → Ω → Bkg N → ℝ)
    (fi : ∀ i ∈ s, Integrable (fun z : Bkg N × Ω => f i z.2 z.1) ((linkHaar N).prod ν))
    (gi : ∀ i ∈ s, Integrable
      (fun z : Bkg N × Ω => f i z.2 (L i z.2 * z.1)) ((linkHaar N).prod ν))
    (p r : Bkg N → ℝ) (pii : Integrable p (linkHaar N)) (ri : Integrable r (linkHaar N))
    (D : ℝ) (start : ∀ U, p U ≤ ∑ i ∈ s, ∫ h, f i h (L i h * U) ∂ν)
    (cap : ∀ U, (∑ i ∈ s, ∫ h, f i h U ∂ν) ≤ D * (pay β b e 0 U + r U)) :
    (∫ U, p U ∂linkHaar N) ≤ D * (‖Z.coeff 0‖ + ∫ U, r U ∂linkHaar N) := by
  obtain ⟨vi,law⟩ := pay_law a β b sym e n even ha Z vac 0
  have left (i) (hi : i ∈ s) :
      Integrable (fun U => ∫ h, f i h (L i h * U) ∂ν) (linkHaar N) :=
    (gi i hi).integral_prod_left
  have right (i) (hi : i ∈ s) :
      Integrable (fun U => ∫ h, f i h U ∂ν) (linkHaar N) :=
    (fi i hi).integral_prod_left
  calc
    _ ≤ ∫ U, ∑ i ∈ s, ∫ h, f i h (L i h * U) ∂ν ∂linkHaar N :=
      integral_mono pii (integrable_finsetSum s left) start
    _ = ∫ U, ∑ i ∈ s, ∫ h, f i h U ∂ν ∂linkHaar N := by
      rw [integral_finsetSum s left,integral_finsetSum s right]
      exact Finset.sum_congr rfl fun i hi =>
        shift_integral ν (L i) (f i) (fi i hi) (gi i hi)
    _ ≤ ∫ U, D * (pay β b e 0 U + r U) ∂linkHaar N :=
      integral_mono (integrable_finsetSum s right) ((vi.add ri).const_mul D) cap
    _ = _ := by rw [integral_const_mul,integral_add vi ri,law]

omit [SFinite ν] in
/-- The conditional density of preimages is only multiplied by the
endpoint mark. No independence of the gauge and fermion weights is assumed. -/
theorem inverse_cap (s : Finset ι) (x : ι → ℝ) (h : ι → Ω → ℝ)
    (q C : ℝ) (qp : 0 ≤ q) (xp : ∀ i ∈ s, 0 ≤ x i)
    (small : ∀ i ∈ s, (∫ u, h i u ∂ν) ≤ q)
    (sum : ∑ i ∈ s, x i ≤ C) :
    (∑ i ∈ s, ∫ u, x i * h i u ∂ν) ≤ q*C := by
  simp_rw [integral_const_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left sum qp)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_comm q]
  exact mul_le_mul_of_nonneg_left (small i hi) (xp i hi)

/-- Remove a mode-heavy exception, leaving the entire remaining deletion
on the right. No division by the original integrated vacuum is needed. -/
theorem absorb (total bad rest z q m : ℝ)
    (split : total ≤ bad + rest) (lower : m*bad ≤ q*(z+total))
    (mp : 0 ≤ m) :
    (m-q)*total ≤ m*rest + q*z := by
  linarith only [lower,mul_le_mul_of_nonneg_left split mp]

include even ha vac in
/-- The paired first-deletion payment on an actual event. -/
theorem first (p r : Bkg N → ℝ)
    (pii : Integrable p (linkHaar N)) (ri : Integrable r (linkHaar N))
    (pn : ∀ U, 0 ≤ p U) (rn : ∀ U, 0 ≤ r U)
    (pair : ∀ U, p U ^ 2 ≤ pay β b e 0 U * r U) :
    (∫ U, p U ∂linkHaar N) ≤ Real.sqrt (‖Z.coeff 0‖ * ∫ U, r U ∂linkHaar N) := by
  obtain ⟨vi,law⟩ := pay_law a β b sym e n even ha Z vac 0
  rw [← law]
  exact geometric _ _ _ _ pii vi ri pn (pay_nonneg β b sym e n even 0) rn pair

end Array1655
