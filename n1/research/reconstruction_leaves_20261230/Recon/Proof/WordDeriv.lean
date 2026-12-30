import Recon.Proof.FormAtWords
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The derivative of a label is the derivative of the density of the word -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon
namespace Der

/-- The integral of a derivative is zero. -/
theorem integral_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {F F' : E → ℂ} {v : E} (iF : Integrable F m) (iF' : Integrable F' m) (h : ∀ x, HasLineDerivAt ℝ F (F' x) x v) :
    ∫ x, F' x ∂m = 0 := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := m) (B := ContinuousLinearMap.mul ℝ ℂ) (v := v)
    (f := fun _ => (1 : ℂ)) (f' := fun _ => 0) (g := F) (g' := F') (by simp) (by simpa using iF') (by simpa using iF)
    (fun x => by simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℂ)) h
  simpa using this

/-- The derivative of a test function in the direction `μ`. -/
abbrev d (μ : Fin 4) (h : Test) : Test := SchwartzMap.pderivCLM ℝ (EuclideanSpace.single μ (1 : ℝ)) h

theorem d_apply (μ) (h : Test) (x : E4) : d μ h x = fderiv ℝ h x (EuclideanSpace.single μ 1) := rfl

theorem d_support (μ) (h : Test) : tsupport (d μ h) ⊆ tsupport h :=
  closure_minimal (fun x hx => by
    by_contra n
    exact hx (by rw [d_apply, fderiv_of_not_mem_tsupport (𝕜 := ℝ) n]; rfl)) (isClosed_tsupport _)

theorem d_compact {μ} {h : Test} (c : HasCompactSupport h) : HasCompactSupport (d μ h) :=
  c.of_isClosed_subset (isClosed_tsupport _) (d_support μ h)

theorem d_line (μ) (h : Test) (x : E4) : HasDerivAt (fun t : ℝ => h (x + t • EuclideanSpace.single μ (1 : ℝ))) (d μ h x) 0 :=
  (h.differentiableAt.hasFDerivAt).hasLineDerivAt _

variable {S : Schwinger} {G : Points} {o : Ops}

/-- The label `der μ V` is minus the label `V` with the derivative of the test function. -/
theorem val_der (ax : Axioms S G o) {l m : Wd} {V : LatticeGap.Label} {h : Test} (μ : Fin 4) (O : Ordered (l ++ (V, h) :: m)) :
    val S (l ++ (o.der μ V, h) :: m) = -val S (l ++ (V, d μ h) :: m) := by
  classical
  obtain ⟨n, i, V', f, e⟩ := Label.split₂ l m
  rw [e] at O
  have t := One.timeOrdered_word O
  set g := Function.update f i h with hg
  have sub (j) : tsupport (Function.update f i (d μ h) j) ⊆ tsupport (g j) := by
    by_cases q : j = i
    · subst q; simpa [hg] using d_support μ h
    · simp [hg, q]
  have t' : TimeOrdered (Function.update f i (d μ h)) :=
    ⟨fun j => (t.1 j).of_isClosed_subset (isClosed_tsupport _) (sub j), fun i j ij x hx y hy => t.2 i j ij x (sub _ hx) y (sub _ hy)⟩
  rw [e, e, val_word, val_word, ax.points.kernel _ _ _ t, ax.points.kernel _ _ _ t', eq_neg_iff_add_eq_zero]
  have inj {x : Fin n → E4} (hx : ∀ j, x j ∈ tsupport (g j)) : Function.Injective x := later_inj fun i j ij => t.2 i j ij _ (hx i) _ (hx j)
  have int (V) {f} (t : TimeOrdered f) : Integrable fun x => G n x V * ∏ j, f j (x j) := by
    have := One.integrable (ax.points.smooth _ V).continuousOn f t.1 fun x hx =>
      later_inj fun i j ij => t.2 i j ij _ (hx i trivial) _ (hx j trivial)
    simpa only [smul_eq_mul, mul_comm] using this
  rw [← integral_add (int _ t) (int _ t')]
  haveI : (volume : Measure (Fin n → E4)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  let v : Fin n → E4 := Pi.single i (EuclideanSpace.single μ (1 : ℝ))
  refine integral_line (F := fun x => G n x (Function.update V' i V) * ∏ j, g j (x j)) (v := v) (int _ t)
    ((int _ t).add (int _ t')) fun x => ?_
  have mv (t : ℝ) : x + t • v = Function.update x i (x i + t • EuclideanSpace.single μ (1 : ℝ)) := by
    funext j
    by_cases q : j = i
    · subst q; simp [v]
    · simp [q, v]
  have split (k : Test) (y : E4) : ∏ j, Function.update f i k j (Function.update x i y j) = k y * ∏ j ∈ Finset.univ.erase i, f j (x j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  have split' (k : Test) : ∏ j, Function.update f i k j (x j) = k (x i) * ∏ j ∈ Finset.univ.erase i, f j (x j) := by
    simpa using split k (x i)
  unfold HasLineDerivAt
  simp only [mv]
  by_cases hx : ∀ j, x j ∈ tsupport (g j)
  · have a := ax.der n i (Function.update V' i V) x μ (inj hx)
    rw [Function.update_self, Function.update_idem] at a
    have b := (d_line μ h (x i)).mul_const (∏ j ∈ Finset.univ.erase i, f j (x j))
    have c := a.mul b
    simp only [zero_smul, add_zero, Function.update_eq_self] at c
    simpa only [hg, split, split'] using c
  · push_neg at hx
    obtain ⟨j, hj⟩ := hx
    have z : ∏ j, g j (x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport (f := g j) hj)
    have z' : ∏ j, Function.update f i (d μ h) j (x j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport (f := Function.update f i (d μ h) j) fun q => hj (sub j q))
    rw [z, z', mul_zero, mul_zero, add_zero]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_
    have c : Continuous fun t : ℝ => Function.update x i (x i + t • EuclideanSpace.single μ (1 : ℝ)) j := by
      have : Continuous fun t : ℝ => x + t • v := by fun_prop
      simpa only [mv] using (continuous_apply j).comp this
    filter_upwards [c.continuousAt.eventually_mem (s := (tsupport (g j))ᶜ) ((isClosed_tsupport _).isOpen_compl.mem_nhds (by simpa using hj))] with t ht
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport (f := g j) ht), mul_zero]

/-- If `w` is the density of the label `V`, then the derivative of `w` is the density of the derivative of `V`. -/
theorem density_der (ax : Axioms S G o) {l m : Wd} {V : LatticeGap.Label} (μ : Fin 4) {ε : ℝ} {w : E4 → ℂ} (cw : ContDiffOn ℝ ∞ w {x | |x 0| < ε})
    (O : ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| < ε) → Ordered (l ++ (V, h) :: m))
    (hw : ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| < ε) → val S (l ++ (V, h) :: m) = ∫ x, h x * w x) :
    ContinuousOn (fun x => fderiv ℝ w x (EuclideanSpace.single μ 1)) {x | |x 0| < ε} ∧
    ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| < ε) →
      val S (l ++ (o.der μ V, h) :: m) = ∫ x, h x * fderiv ℝ w x (EuclideanSpace.single μ 1) := by
  have c : ContinuousOn (fun x => fderiv ℝ w x (EuclideanSpace.single μ 1)) {x | |x 0| < ε} :=
    (cw.continuousOn_fderiv_of_isOpen (slab_open ε) (by simp)).clm_apply continuousOn_const
  refine ⟨c, fun h ch s => ?_⟩
  have s' : ∀ x ∈ tsupport (d μ h), |x 0| < ε := fun x hx => s x (d_support μ h hx)
  have i1 := slab_integrable cw.continuousOn (d_compact (μ := μ) ch) s'
  have i2 := slab_integrable c ch s
  rw [val_der ax μ (O h ch s), hw _ (d_compact ch) s', neg_eq_iff_add_eq_zero, ← integral_add i1 i2]
  refine integral_line (F := fun x => h x * w x) (v := EuclideanSpace.single μ (1 : ℝ)) (slab_integrable cw.continuousOn ch s) (i1.add i2) fun x => ?_
  by_cases hx : x ∈ tsupport h
  · have a := ((cw.contDiffAt ((slab_open ε).mem_nhds (s x hx))).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (EuclideanSpace.single μ (1 : ℝ))
    have b := (h.differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt (EuclideanSpace.single μ (1 : ℝ))
    have := HasDerivAt.mul b a
    simpa [HasLineDerivAt] using this
  · have z : h =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.1 hx
    have : HasFDerivAt (fun x => h x * w x) (0 : E4 →L[ℝ] ℂ) x := (hasFDerivAt_const 0 x).congr_of_eventuallyEq (by
      filter_upwards [z] with y hy; simp [hy])
    have := this.hasLineDerivAt (EuclideanSpace.single μ (1 : ℝ))
    simpa [image_eq_zero_of_nmem_tsupport hx, image_eq_zero_of_nmem_tsupport fun q => hx (d_support μ h q)] using this

end Der
end Recon
