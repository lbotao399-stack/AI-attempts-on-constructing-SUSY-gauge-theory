import Coverage
import Response

/-! Finite concentration and event transfer with the original gauge and Pfaffian weights. -/
set_option autoImplicit false
set_option maxRecDepth 7000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat Actual1655 Actual1655.Transport
open MeasureTheory Gauge1655 Moment1655 Opening1655
open scoped Polynomial
namespace Complement1655

variable {N : Side} (β : ℝ) (b : Faces N)

/-- Weighted joint subset bounds imply the exponential-moment bound.
The subset functions may depend on all links. -/
theorem incidence {ι : Type} (S : Finset ι) (x : ι → Bkg N → ℝ) (d : ℝ)
    (fi : ∀ t ∈ S.powerset, Integrable
      (fun U => gaugeDensity β b U * ∏ i ∈ t, x i U) (linkHaar N))
    (joint : ∀ t ∈ S.powerset,
      (∫ U, gaugeDensity β b U * ∏ i ∈ t, x i U ∂linkHaar N) ≤
        (∫ U, gaugeDensity β b U ∂linkHaar N) * d ^ t.card) :
    Integrable (fun U => gaugeDensity β b U * ∏ i ∈ S, (1 + x i U)) (linkHaar N) ∧
    (∫ U, gaugeDensity β b U * ∏ i ∈ S, (1 + x i U) ∂linkHaar N) ≤
      (∫ U, gaugeDensity β b U ∂linkHaar N) * (1+d)^S.card := by
  have expand : (fun U => gaugeDensity β b U * ∏ i ∈ S, (1 + x i U)) =
      fun U => ∑ t ∈ S.powerset, gaugeDensity β b U * ∏ i ∈ t, x i U := by
    funext U
    rw [Finset.prod_one_add, Finset.mul_sum]
  rw [expand]
  refine ⟨integrable_finsetSum S.powerset fi, ?_⟩
  rw [integral_finsetSum S.powerset fi]
  apply le_trans (Finset.sum_le_sum joint)
  rw [← Finset.mul_sum]
  have const := Finset.prod_one_add (f := fun _ : ι => d) S
  simp only [Finset.prod_const] at const
  rw [const]

/-- A Chernoff estimate for an arbitrary event, allowing a band restriction. -/
theorem rare {ι : Type} (S : Finset ι) (x : ι → Bkg N → ℝ) (d : ℝ)
    (fi : ∀ t ∈ S.powerset, Integrable
      (fun U => gaugeDensity β b U * ∏ i ∈ t, x i U) (linkHaar N))
    (joint : ∀ t ∈ S.powerset,
      (∫ U, gaugeDensity β b U * ∏ i ∈ t, x i U ∂linkHaar N) ≤
        (∫ U, gaugeDensity β b U ∂linkHaar N) * d ^ t.card)
    (nn : ∀ i ∈ S, ∀ U, 0 ≤ x i U)
    (E : Set (Bkg N)) (me : MeasurableSet E) (L : ℝ)
    (hit : ∀ U ∈ E, L ≤ ∏ i ∈ S, (1 + x i U)) :
    L * (∫ U, E.indicator (gaugeDensity β b) U ∂linkHaar N) ≤
      (∫ U, gaugeDensity β b U ∂linkHaar N) * (1+d)^S.card := by
  obtain ⟨pii,payoff⟩ := incidence β b S x d fi joint
  rw [← integral_const_mul]
  refine le_trans (integral_mono (((gauge_integrable β b).indicator me).const_mul L) pii ?_) payoff
  intro U
  dsimp only
  by_cases hu : U ∈ E
  · rw [Set.indicator_of_mem hu, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hit U hu) (gauge_nonneg β b U)
  · rw [Set.indicator_of_notMem hu, mul_zero]
    exact mul_nonneg (gauge_nonneg β b U) (Finset.prod_nonneg fun i hi =>
      add_nonneg zero_le_one (nn i hi U))

/-- The weighted pair deletion can be dominated on an exceptional set by a
single clipped second moment. There is no factorization of the tilted measure. -/
theorem clip_event (E : Set (Bkg N)) (me : MeasurableSet E)
    (r v : Bkg N → ℝ) (ri : Integrable r (linkHaar N)) (vi : Integrable v (linkHaar N))
    (rn : ∀ U, 0 ≤ r U) (vn : ∀ U, 0 ≤ v U)
    (point : ∀ U ∈ E, r U ^ 2 ≤ gaugeDensity β b U * v U) :
    (∫ U, E.indicator r U ∂linkHaar N) ≤
      Real.sqrt ((∫ U, E.indicator (gaugeDensity β b) U ∂linkHaar N) *
        (∫ U, v U ∂linkHaar N)) := by
  apply geometric _ _ _ _ (ri.indicator me) ((gauge_integrable β b).indicator me) vi
    (Set.indicator_nonneg (fun U _ => rn U))
    (Set.indicator_nonneg (fun U _ => gauge_nonneg β b U)) vn
  intro U
  by_cases hu : U ∈ E
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
    exact point U hu
  · simp [Set.indicator_of_notMem hu]

variable (a : ℝ) (sym : SymmetricFaces b) (e : Spectral.Order N)
    (n : ℕ) (even : N.val = 2*n) (ha : 0 < a)
    (Z : ℂ[X]) (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
include even ha vac in
/-- A first deletion with the original oriented vacuum and all rank changes.
Here p is its Haar integrand and r is the paired deletion integrand.
The two algebraic estimates are required only on E. -/
theorem first_event (E : Set (Bkg N)) (me : MeasurableSet E)
    (p r v : Bkg N → ℝ) (pii : Integrable p (linkHaar N))
    (ri : Integrable r (linkHaar N)) (vi : Integrable v (linkHaar N))
    (pn : ∀ U, 0 ≤ p U) (rn : ∀ U, 0 ≤ r U) (vn : ∀ U, 0 ≤ v U)
    (pair : ∀ U ∈ E, p U ^ 2 ≤ pay β b e 0 U * r U)
    (dom : ∀ U ∈ E, r U ^ 2 ≤ gaugeDensity β b U * v U) :
    (∫ U, E.indicator p U ∂linkHaar N) ≤
      Real.sqrt (‖Z.coeff 0‖ *
        Real.sqrt ((∫ U, E.indicator (gaugeDensity β b) U ∂linkHaar N) *
          (∫ U, v U ∂linkHaar N))) := by
  obtain ⟨wi,law⟩ := pay_law a β b sym e n even ha Z vac 0
  have sq (U) : E.indicator p U ^ 2 ≤ pay β b e 0 U * E.indicator r U := by
    by_cases m : U ∈ E
    · rw [Set.indicator_of_mem m,Set.indicator_of_mem m]
      exact pair U m
    · simp [Set.indicator_of_notMem m]
  have h := geometric _ _ _ _ (pii.indicator me) wi (ri.indicator me)
    (Set.indicator_nonneg (fun U _ => pn U))
    (pay_nonneg β b sym e n even 0)
    (Set.indicator_nonneg (fun U _ => rn U)) sq
  rw [law] at h
  exact h.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (clip_event β b E me r v ri vi rn vn dom) (norm_nonneg _)))

include even ha vac in
/-- Weighted endpoint comparison on the complement of the exceptional set.
Every marked image and all competing endpoint bands are charged together
by the same capacity constraint. -/
theorem payment {ι : Type} (S : Finset ι)
    (maps : ι → Bkg N ≃ᵐ Bkg N)
    (mp : ∀ i ∈ S, MeasurePreserving (maps i) (linkHaar N) (linkHaar N))
    (q : ι → Bkg N → ℝ) (qi : ∀ i ∈ S, Integrable (q i) (linkHaar N))
    (qn : ∀ i ∈ S, ∀ U, 0 ≤ q i U)
    (B : ℝ) (cap : ∀ U, ∑ i ∈ S, q i U ≤ B * pay β b e 0 U)
    (E : Set (Bkg N)) (me : MeasurableSet E)
    (r v : Bkg N → ℝ) (ri : Integrable r (linkHaar N)) (vi : Integrable v (linkHaar N))
    (rn : ∀ U, 0 ≤ r U) (vn : ∀ U, 0 ≤ v U)
    (point : ∀ U ∈ E, r U ^ 2 ≤ gaugeDensity β b U * v U)
    (good : ∀ U ∉ E, r U ≤ ∑ i ∈ S, q i (maps i U)) :
    (∫ U, r U ∂linkHaar N) ≤ B * ‖Z.coeff 0‖ +
      Real.sqrt ((∫ U, E.indicator (gaugeDensity β b) U ∂linkHaar N) *
        (∫ U, v U ∂linkHaar N)) := by
  have er := ri.indicator me
  have h (U) : (r - E.indicator r) U ≤ ∑ i ∈ S, q i (maps i U) := by
    rw [Pi.sub_apply]
    by_cases m : U ∈ E
    · rw [Set.indicator_of_mem m,sub_self]
      exact Finset.sum_nonneg fun i hi => qn i hi _
    · rw [Set.indicator_of_notMem m,sub_zero]
      exact good U m
  have u := Opening1655.transport a β b sym e n even ha Z vac 0 S maps mp B _
    (ri.sub er) q qi h cap
  simp only [Pi.sub_apply] at u
  rw [integral_sub ri er] at u
  exact (sub_le_iff_le_add.mp u).trans
    (add_le_add le_rfl (clip_event β b E me r v ri vi rn vn point))


/-- Finite chessboard induction. For any pattern scoring above one, a
reflection yields two patterns, reducing the combined interface count.
The score is the normalized partition integral. -/
theorem filling {α : Type} [Fintype α] (score : α → ℝ) (interfaces : α → ℕ)
    (nn : ∀ x, 0 ≤ score x)
    (reflect : ∀ x, 1 < score x → ∃ y z,
      score x * score x ≤ score y * score z ∧
      interfaces y + interfaces z < 2 * interfaces x) (x : α) :
    score x ≤ 1 := by
  classical
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ score
    ⟨x,Finset.mem_univ _⟩
  have h (i) := hu i (Finset.mem_univ i)
  let S := Finset.univ.filter (fun i => score i = score u)
  have mem (i) (e : score i = score u) : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  obtain ⟨v,vS,hv⟩ := Finset.exists_min_image S interfaces ⟨u,mem u rfl⟩
  have eq : score v = score u := (Finset.mem_filter.mp vS).2
  by_contra! fail
  have pos := fail.trans_le (h x)
  obtain ⟨y,z,sc,red⟩ := reflect v (eq.symm ▸ pos)
  rw [eq] at sc
  have full (i j : α) (p : score u * score u ≤ score i * score j) :
      interfaces v ≤ interfaces i := by
    apply hv i
    apply mem
    refine (h i).eq_or_lt.resolve_right (fun sl => ?_)
    exact (not_lt.mpr p) ((mul_le_mul_of_nonneg_left (h j) (nn i)).trans_lt
      (mul_lt_mul_of_pos_right sl (lt_trans zero_lt_one pos)))
  have fy := full y z sc
  rw [mul_comm (score y)] at sc
  have fz := full z y sc
  omega

end Complement1655
