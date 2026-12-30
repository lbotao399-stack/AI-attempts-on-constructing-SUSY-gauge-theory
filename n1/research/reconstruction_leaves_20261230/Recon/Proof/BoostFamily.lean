import Recon.Proof.BoostFamilyAlg

/-! # The node `BoostFamily`

`w s = ∫ ∏ f_j(x_j) ⟪y, A (V turned by boost s) (cboost s (euclid x))⟫ dx`. For `|im s| < δ` the points stay in the tube: the imaginary part of `s`
is a small Euclidean rotation, which keeps the order in time of the supports, the real part is a Lorentz map. The integrand is holomorphic in `s` by
`expand`. At `s = it` the change of variables `x ↦ spinPt x` gives the average of the turned word. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon
namespace BoostFam

theorem positive_iff {n : ℕ} (V : Fin n → Label) (f : Fin n → Test) : Positive (word V f) ↔ (∀ j, HasCompactSupport (f j)) ∧
    (∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x 0 < y 0) ∧ ∀ j, ∀ x ∈ tsupport (f j), 0 < x 0 := by
  simp only [Positive, Ordered, word, List.pairwise_ofFn, List.forall_mem_ofFn_iff, and_assoc]

/-- A small rotation keeps the order in time of the supports. -/
theorem margin (k : Fin 3) {n : ℕ} {f : Fin n → Test} (hc : ∀ j, HasCompactSupport (f j))
    (hl : ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x 0 < y 0) (hp : ∀ j, ∀ x ∈ tsupport (f j), 0 < x 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → (∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), spinPt k t x 0 < spinPt k t y 0) ∧
      ∀ j, ∀ x ∈ tsupport (f j), 0 < spinPt k t x 0 := by
  have a : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i < j → ∀ p ∈ tsupport (f i) ×ˢ tsupport (f j), spinPt k t p.1 0 < spinPt k t p.2 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ij : i < j
    swap
    · simp [ij]
    simp only [ij, true_implies]
    refine ((hc i).isCompact.prod (hc j).isCompact).eventually_forall_of_forall_eventually fun p hp => ?_
    simp only [spinPt_time]
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simpa using hl i j ij _ hp.1 _ hp.2
  have b : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, ∀ x ∈ tsupport (f j), 0 < spinPt k t x 0 := by
    refine eventually_all.mpr fun j => (hc j).isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    simp only [spinPt_time]
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simpa using hp j x hx
  obtain ⟨δ, d0, h⟩ := Metric.eventually_nhds_iff.mp (a.and b)
  refine ⟨δ, d0, fun t ht => ?_⟩
  obtain ⟨p, q⟩ := h (show dist t 0 < δ by simpa using ht)
  exact ⟨fun i j ij x hx y hy => p i j ij (x, y) ⟨hx, hy⟩, q⟩

/-- The turned word is determined. -/
theorem turned_eq {o : Ops} {A B : SL2} {R : E4 ≃ₗᵢ[ℝ] E4} (hR : ∀ x, euc (R x) = A.1 * euc x * B.1ᵀ) {l l' : Wd} (h : Turned o A B l l') :
    l' = l.map fun p => (o.rot (A, B) p.1, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv p.2) := by
  induction h with
  | nil => rfl
  | @cons p q l l' h _ ih =>
    rw [List.map_cons, ← ih]
    refine congrArg (· :: l') (Prod.ext h.1 (SchwartzMap.ext fun x => ?_))
    exact h.2 (R.symm x) x (by rw [← hR, R.apply_symm_apply])

variable {n : ℕ}

theorem prod_zero {f : Fin n → Test} {x : Fin n → E4} (hx : x ∉ Set.univ.pi fun j => tsupport (f j)) : ∏ j, f j (x j) = 0 := by
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport hj)

theorem prod_cont (f : Fin n → Test) : Continuous fun x : Fin n → E4 => ∏ j, f j (x j) :=
  continuous_finset_prod _ fun j _ => (f j).continuous.comp (continuous_apply j)

/-- A function that is continuous on the supports is integrable against the product. -/
theorem prod_integrable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f : Fin n → Test} (hc : ∀ j, HasCompactSupport (f j))
    {g : (Fin n → E4) → H} (hg : ContinuousOn g (Set.univ.pi fun j => tsupport (f j))) : Integrable fun x => (∏ j, f j (x j)) • g x := by
  refine (integrableOn_iff_integrable_of_support_subset (s := Set.univ.pi fun j => tsupport (f j)) fun x hx => ?_).mp
    (((prod_cont f).continuousOn.smul hg).integrableOn_compact (isCompact_univ_pi hc))
  by_contra h
  exact hx (by simp only [prod_zero h, zero_smul])

/-- An integral over the supports of a finite sum of holomorphic functions at boosted points. No theory. -/
theorem family_holo {f : Fin n → Test} (hc : ∀ j, HasCompactSupport (f j)) {k : Fin 3} {δ : ℝ}
    (mem : ∀ s : ℂ, |s.im| < δ → ∀ x ∈ Set.univ.pi fun j => tsupport (f j), cboost k s (euclid x) ∈ tubeP n) {ι : Type} [Fintype ι]
    {a : ι → ℂ → ℂ} (da : ∀ i, Differentiable ℂ (a i)) {G : ι → (Fin n → Fin 4 → ℂ) → ℂ} (dG : ∀ i, DifferentiableOn ℂ (G i) (tubeP n))
    {g : ℂ → (Fin n → E4) → ℂ}
    (ge : ∀ s : ℂ, |s.im| < δ → ∀ x ∈ Set.univ.pi fun j => tsupport (f j), g s x = ∑ i, a i s * G i (cboost k s (euclid x))) :
    DifferentiableOn ℂ (fun s => ∫ x, (∏ j, f j (x j)) * g s x) {s | |s.im| < δ} := by
  intro s hs
  let C : Set (Fin n → E4) := Set.univ.pi fun j => tsupport (f j)
  have cC : IsCompact C := isCompact_univ_pi hc
  have mC : MeasurableSet C := cC.isClosed.measurableSet
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp cC
  let μ : Measure C := Measure.comap Subtype.val volume
  haveI : IsFiniteMeasure μ := ⟨by
    rw [(MeasurableEmbedding.subtype_coe mC).comap_apply, Set.image_univ, Subtype.range_coe]; exact cC.measure_lt_top⟩
  have sub (g : (Fin n → E4) → ℂ) : ∫ x : C, g x * ∏ j, f j (x.1 j) ∂μ = ∫ x, (∏ j, f j (x j)) * g x := by
    rw [integral_subtype_comap mC fun x => g x * ∏ j, f j (x j),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [prod_zero hx, mul_zero]]
    simp only [mul_comm]
  have oD : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  let P : C → ℂ := fun x => ∏ j, f j (x.1 j)
  have cP : Continuous P := (prod_cont f).comp continuous_subtype_val
  have := holo_int μ oD (fun (x : C) s => g s x.1) ?_ (fun x => ?_) P cP (HasCompactSupport.of_compactSpace _) hs
  · have e : (fun s => ∫ x, (∏ j, f j (x j)) * g s x) = fun s => ∫ x : C, g s x.1 * P x ∂μ := funext fun s => (sub (g s)).symm
    rw [e]
    exact this.differentiableAt.differentiableWithinAt
  · refine ContinuousOn.congr (f := fun p : C × ℂ => ∑ i, a i p.2 * G i (cboost k p.2 (euclid p.1.1))) ?_ fun p hp => ge _ hp.2 _ p.1.2
    refine continuousOn_finset_sum _ fun i _ => ((da i).continuous.comp continuous_snd).continuousOn.mul ?_
    refine (dG i).continuousOn.comp (f := fun p : C × ℂ => cboost k p.2 (euclid p.1.1)) (Continuous.continuousOn ?_) fun p hp => mem _ hp.2 _ p.1.2
    have ce : Continuous fun p : C × ℂ => euclid p.1.1 := euclid_continuous.comp (continuous_subtype_val.comp continuous_fst)
    exact (cboost_cont k n).comp (f := fun p : C × ℂ => (p.2, euclid p.1.1)) (continuous_snd.prodMk ce)
  · refine DifferentiableOn.congr (f := fun s => ∑ i, a i s * G i (cboost k s (euclid x.1))) ?_ fun s hs => ge s hs _ x.2
    exact DifferentiableOn.sum fun i _ => (da i).differentiableOn.mul
      ((dG i).comp (cboost_diff k _).differentiableOn fun s hs => mem s hs _ x.2)

end BoostFam

open BoostFam

/-- **The node `BoostFamily`.** -/
theorem boostFamily (hT : TubeLorentz) : BoostFamily := by
  intro S G o _ K U Ω φ c κ hκ A hA av k n V f pF
  obtain ⟨hc, hl, hp⟩ := (positive_iff V f).mp pF
  obtain ⟨δ, d0, hδ⟩ := margin k hc hl hp
  refine ⟨δ, d0, fun y => ?_⟩
  let C : Set (Fin n → E4) := Set.univ.pi fun j => tsupport (f j)
  -- the points stay in the tube
  have mem {s : ℂ} (hs : |s.im| < δ) {x : Fin n → E4} (hx : x ∈ C) : cboost k s (euclid x) ∈ tubeP n := by
    obtain ⟨p, q⟩ := hδ _ hs
    have m := euclid_memP (x := fun j => spinPt k s.im (x j))
      ⟨fun i j ij => p i j ij _ (hx i trivial) _ (hx j trivial), fun j => q j _ (hx j trivial)⟩
    rw [spinPt_euclid] at m
    have := hT.1 (M k s.re) n _ m
    rwa [(boostGeometry k).1 s.re _ rfl, ← (boostGeometry k).2.2, Complex.re_add_im] at this
  let L (s : ℂ) (j : Fin n) : Label := o.rot (M k s, N k s) (V j)
  obtain ⟨ι, _, W, a, da, hW⟩ := expand (T := raw K U Ω φ) c hκ hA L fun j => label_expand o k (V j)
  let g (s : ℂ) (x : Fin n → E4) : ℂ := ⟪y, (A n (L s) (cboost k s (euclid x)) : K.H)⟫_ℂ
  have ge {s : ℂ} (hs : |s.im| < δ) {x : Fin n → E4} (hx : x ∈ C) : g s x = ∑ i, a i s * ⟪y, (A n (W i) (cboost k s (euclid x)) : K.H)⟫_ℂ := by
    change ⟪y, _⟫_ℂ = _
    rw [hW s _ (mem hs hx), inner_sum]
    exact Finset.sum_congr rfl fun i _ => inner_smul_right _ _ _
  refine ⟨fun s => ∫ x, (∏ j, f j (x j)) * g s x, fun s hs => ?_, fun t B B' hB hB' => ?_, fun t B B' F ht hB hB' tF => ?_⟩
  · exact family_holo hc (k := k) (fun s hs x hx => mem hs hx) da (G := fun i z => ⟪y, (A n (W i) z : K.H)⟫_ℂ) (fun i => hA.hol n (W i) y) (g := g)
      (fun s hs x hx => ge hs hx) s hs
  · obtain rfl : B = M k t := Subtype.ext hB
    obtain rfl : B' = N k t := Subtype.ext (hB'.trans (boost_conj k t))
    have e (x : Fin n → E4) : clor (M k t) (euclid x) = cboost k t (euclid x) := (boostGeometry k).1 t (M k t) rfl n _
    simp only [e]; rfl
  · obtain rfl : B = M k (t * I) := Subtype.ext hB
    obtain rfl : B' = N k (t * I) := Subtype.ext hB'
    have uN : (N k (t * I)).1 ∈ unitaryGroup (Fin 2) ℂ := by
      refine Matrix.mem_unitaryGroup_iff'.mpr ?_
      have := congrArg Matrix.transpose (Matrix.mem_unitaryGroup_iff.mp (boost_unitary k t))
      rwa [Matrix.transpose_mul, Matrix.transpose_one] at this
    obtain ⟨R, hR⟩ := Xi.exists_rotation (M k (t * I)) (N k (t * I)) (boost_unitary k t) uN
    have Rs (x : E4) : R x = spinPt k t x := Plane.euc_inj' ((hR x).trans (spinPt_euc k t x).symm)
    let f' (j : Fin n) : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv (f j)
    have f'R (j) (x : E4) : f' j (R x) = f j x := congrArg (f j) (R.symm_apply_apply x)
    have sf (j) {x : E4} (hx : x ∈ tsupport (f' j)) : ∃ x' ∈ tsupport (f j), x = spinPt k t x' :=
      ⟨R.symm x, closure_minimal (t := R.symm ⁻¹' tsupport (f j)) (fun z hz => subset_tsupport (f j) hz)
        ((isClosed_tsupport (f j)).preimage R.symm.continuous) hx, by rw [← Rs, R.apply_symm_apply]⟩
    have eF : F = word (L (t * I)) f' := by
      rw [turned_eq hR tF, word, List.map_ofFn]; rfl
    obtain ⟨p, q⟩ := hδ t ht
    have pF' : Positive (word (L (t * I)) f') := (positive_iff _ _).mpr ⟨fun j => (hc j).comp_homeomorph R.symm.toHomeomorph,
      fun i j ij x hx y hy => by
        obtain ⟨x', mx, rfl⟩ := sf i hx
        obtain ⟨y', my, rfl⟩ := sf j hy
        exact p i j ij x' mx y' my,
      fun j x hx => by
        obtain ⟨x', mx, rfl⟩ := sf j hx
        exact q j x' mx⟩
    have v : MeasurePreserving (fun (x : Fin n → E4) j => R (x j)) := volume_preserving_pi fun _ => R.measurePreserving
    have e : MeasurableEmbedding (fun (x : Fin n → E4) j => R (x j)) := (Homeomorph.piCongrRight fun _ : Fin n => R.toHomeomorph).measurableEmbedding
    have it : |((t : ℂ) * I).im| < δ := by simpa using ht
    rw [eF, av n _ f' pF', ← v.integral_comp e]
    simp only [f'R]
    simp only [Rs, spinPt_euclid]
    rw [← integral_inner (prod_integrable hc ?_)]
    · simp only [inner_smul_right]; rfl
    · exact (hA.cont n _).comp ((cboost_cont k n).comp (continuous_const.prodMk euclid_continuous)).continuousOn fun x hx => mem it hx

example : TubeLorentz → BoostFamily := boostFamily

end Recon
