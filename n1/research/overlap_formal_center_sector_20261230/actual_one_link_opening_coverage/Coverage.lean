import HigherLaw

/-! Finite transport of the actual oriented mass coefficients by an
endpoint family under full link Haar. -/
set_option autoImplicit false
set_option maxRecDepth 7000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat Actual1655 Actual1655.Transport
open MeasureTheory Gauge1655 Moment1655
open scoped Polynomial
namespace Opening1655

variable {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Spectral.Order N) (n : ℕ) (even : N.val = 2*n) (ha : 0 < a)
    (Z : ℂ[X]) (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)

def pay (h : ℕ) (U : Bkg N) : ℝ :=
  gaugeDensity β b U * (Actual1655.Spectral.coeffAt e h U).re

theorem shift_preserves (L : Bkg N) :
    MeasurePreserving (MeasurableEquiv.mulLeft L) (linkHaar N) (linkHaar N) := by
  haveI : Measure.IsMulLeftInvariant (linkHaar N) := by unfold linkHaar; infer_instance
  exact measurePreserving_mul_left _ L

theorem pay_off (h : ℕ) (U : Bkg N) (off : U ∉ supportSet β b) :
    pay β b e h U = 0 := by
  have z : gaugeDensity β b U = 0 := by
    by_contra p
    exact off (subset_closure (Function.mem_support.mpr p))
  rw [pay,z,zero_mul]

include sym even in
theorem pay_nonneg (h : ℕ) (U : Bkg N) : 0 ≤ pay β b e h U := by
  by_cases ok : U ∈ supportSet β b
  · exact weighted_nonneg β b _ (spectral_nonneg β b sym e n even h) ⟨U,ok⟩
  · exact (pay_off β b e h U ok).ge

include even ha vac

theorem pay_law (h : ℕ) :
    Integrable (pay β b e h) (linkHaar N) ∧
      (∫ U, pay β b e h U ∂linkHaar N) = ‖Z.coeff h‖ := by
  let E := supportSet β b
  have m : MeasurableSet E := (isClosed_tsupport _).measurableSet
  have law := spectral_vacuum a β b sym e n even ha Z vac h
  have si : IntegrableOn (pay β b e h) E (linkHaar N) :=
    (integrableOn_iff_comap_subtypeVal m).mpr law.1
  have eq : E.indicator (pay β b e h) = pay β b e h := by
    funext U
    by_cases hx : U ∈ E
    · exact Set.indicator_of_mem hx _
    · exact (Set.indicator_of_notMem hx _).trans (pay_off β b e h U hx).symm
  constructor
  · exact eq ▸ (integrable_indicator_iff m).mpr si
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=linkHaar N) (s:=E)
      (pay_off β b e h), ← integral_subtype_comap m]
    exact law.2.2.symm

theorem transport (h : ℕ) {ι : Type} (S : Finset ι)
    (maps : ι → Bkg N ≃ᵐ Bkg N)
    (mp : ∀ i ∈ S, MeasurePreserving (maps i) (linkHaar N) (linkHaar N))
    (B : ℝ) (f : Bkg N → ℝ) (fi : Integrable f (linkHaar N))
    (q : ι → Bkg N → ℝ)
    (qi : ∀ i ∈ S, Integrable (q i) (linkHaar N))
    (opens : ∀ U, f U ≤ ∑ i ∈ S, q i (maps i U))
    (cap : ∀ U, ∑ i ∈ S, q i U ≤ B * pay β b e h U) :
    (∫ U, f U ∂linkHaar N) ≤ B * ‖Z.coeff h‖ := by
  obtain ⟨wi,ww⟩ := pay_law a β b sym e n even ha Z vac h
  have iq (i) (hi : i ∈ S) : Integrable (fun U => q i (maps i U)) (linkHaar N) :=
    (mp i hi).integrable_comp_of_integrable (qi i hi)
  calc
    _ ≤ ∫ U, ∑ i ∈ S, q i (maps i U) ∂linkHaar N :=
      integral_mono fi (integrable_finsetSum S iq) opens
    _ = ∫ U, ∑ i ∈ S, q i U ∂linkHaar N := by
      rw [integral_finsetSum S iq, integral_finsetSum S qi]
      exact Finset.sum_congr rfl fun i hi =>
        (mp i hi).integral_comp (maps i).measurableEmbedding _
    _ ≤ ∫ U, B * pay β b e h U ∂linkHaar N :=
      integral_mono (integrable_finsetSum S qi) (wi.const_mul B) cap
    _ = _ := by rw [integral_const_mul,ww]


/-- Many disjoint successful endpoints for each starting point.
The number of images improves the undivided bound. -/
theorem packing (h : ℕ) {ι : Type} (S : Finset ι)
    (maps : ι → Bkg N ≃ᵐ Bkg N)
    (mp : ∀ i ∈ S, MeasurePreserving (maps i) (linkHaar N) (linkHaar N))
    (E : ι → Set (Bkg N)) (me : ∀ i ∈ S, MeasurableSet (E i))
    (dis : ∀ i ∈ S, ∀ j ∈ S, ∀ U, U ∈ E i → U ∈ E j → i = j)
    (f : Bkg N → ℝ) (fi : Integrable f (linkHaar N))
    (opens : ∀ U, 0 < f U → ∀ i ∈ S,
      maps i U ∈ E i ∧ f U ≤ pay β b e h (maps i U)) :
    (S.card : ℝ) * (∫ U, f U ∂linkHaar N) ≤ ‖Z.coeff h‖ := by
  let q := fun i => (E i).indicator (pay β b e h)
  have nn := pay_nonneg β b sym e n even h
  have qi (i) (hi : i ∈ S) : Integrable (q i) (linkHaar N) :=
    (pay_law a β b sym e n even ha Z vac h).1.indicator (me i hi)
  have lower (U) : (S.card : ℝ) * f U ≤ ∑ i ∈ S, q i (maps i U) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases pos : 0 < f U
    · obtain ⟨m,t⟩ := opens U pos i hi
      rw [show q i (maps i U) = _ from Set.indicator_of_mem m (pay β b e h)]
      exact t
    · exact (not_lt.mp pos).trans (Set.indicator_nonneg (fun x _ => nn x) _)
  have upper (U) : ∑ i ∈ S, q i U ≤ 1 * pay β b e h U := by
    rw [one_mul]
    by_cases ex : ∃ i ∈ S, U ∈ E i
    · obtain ⟨i,hi,ui⟩ := ex
      rw [Finset.sum_eq_single_of_mem i hi]
      · exact (Set.indicator_of_mem ui (pay β b e h)).le
      · intro j hj ne
        exact Set.indicator_of_notMem (fun uj => ne (dis j hj i hi U uj ui)) _
    · apply le_trans _ (nn U)
      exact (Finset.sum_eq_zero (fun i hi =>
        Set.indicator_of_notMem (fun m => ex ⟨i,hi,m⟩) (pay β b e h))).le
  have est := transport a β b sym e n even ha Z vac h S maps mp 1 _
    (fi.const_mul (S.card : ℝ)) q qi lower upper
  rwa [integral_const_mul,one_mul] at est

end Opening1655
