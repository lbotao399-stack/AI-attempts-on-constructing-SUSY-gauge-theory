import TargetReconstruction.WickClause.Split

/-!
# Interaction from Euclidean data

Two clauses of `Paper.Interacting`: the two-point function of the bilinear is not zero, and one four-point function of the fields `F λ` is not given by
the two-point functions. If one of them fails in real time, then a holomorphic function on the tube has boundary value zero, so it vanishes, also
at the Euclidean points. `interaction_of_scaling` adds the clause on the scaling, which is a hypothesis here.
-/

namespace TargetReconstruction.Wick
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

variable {T : QuantumTheory}

/-! ## Four fields -/

theorem integral_four {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B C D : X → ℂ} (hA : Integrable A μ) (hB : Integrable B μ)
    (hC : Integrable C μ) (hD : Integrable D μ) :
    ∫ x, (A x - B x + C x - D x) ∂μ = ∫ x, A x ∂μ - ∫ x, B x ∂μ + ∫ x, C x ∂μ - ∫ x, D x ∂μ := by
  have ab : Integrable (fun x => A x - B x) μ := hA.sub hB
  have abc : Integrable (fun x => A x - B x + C x) μ := ab.add hC
  rw [integral_sub abc hD, integral_add ab hC, integral_sub hA hB]

theorem spaced_01 : Spaced (n:=4) ![0,1] := ⟨1, by norm_num, 2, fun i => by fin_cases i <;> norm_num⟩
theorem spaced_23 : Spaced (n:=4) ![2,3] := ⟨1, by norm_num, 0, fun i => by fin_cases i <;> norm_num⟩
theorem spaced_02 : Spaced (n:=4) ![0,2] := ⟨2, by norm_num, 0, fun i => by fin_cases i <;> norm_num⟩
theorem spaced_13 : Spaced (n:=4) ![1,3] := ⟨2, by norm_num, -1, fun i => by fin_cases i <;> norm_num⟩
theorem spaced_03 : Spaced (n:=4) ![0,3] := ⟨3, by norm_num, -2, fun i => by fin_cases i <;> norm_num⟩
theorem spaced_12 : Spaced (n:=4) ![1,2] := ⟨1, by norm_num, 1, fun i => by fin_cases i <;> norm_num⟩

theorem pairs_0123 : Function.Bijective (Sum.elim ![0,1] ![2,3] : Fin 2 ⊕ Fin 2 → Fin 4) := by decide
theorem pairs_0213 : Function.Bijective (Sum.elim ![0,2] ![1,3] : Fin 2 ⊕ Fin 2 → Fin 4) := by decide
theorem pairs_0312 : Function.Bijective (Sum.elim ![0,3] ![1,2] : Fin 2 ⊕ Fin 2 → Fin 4) := by decide

/-- The four-point function without its three pairings, on the tube. -/
def defect (T : QuantumTheory) (l : Fin 4 → Field) (z : Fin 4 → Fin 4 → ℂ) : ℂ :=
  T.continued l z - part T l ![0,1] z * part T l ![2,3] z + part T l ![0,2] z * part T l ![1,3] z - part T l ![0,3] z * part T l ![1,2] z

theorem defect_holomorphic (hT : IsWightman T) (l : Fin 4 → Field) : DifferentiableOn ℂ (defect T l) (tube 4) := by
  have p : ∀ s : Fin 2 → Fin 4, StrictMono s → DifferentiableOn ℂ (part T l s) (tube 4) := fun s hs => part_holomorphic hT l hs
  exact (((hT.analytic l).sub ((p _ (by decide)).mul (p _ (by decide)))).add ((p _ (by decide)).mul (p _ (by decide)))).sub
    ((p _ (by decide)).mul (p _ (by decide)))

/-- If all four-point functions with the labels `l` are given by the pairings, then the defect is zero on the tube. -/
theorem defect_zero (hT : IsWightman T) (l : Fin 4 → Field)
    (h : ∀ f : Fin 4 → Test, vev hT l f = vev hT (l ∘ ![0,1]) (f ∘ ![0,1]) * vev hT (l ∘ ![2,3]) (f ∘ ![2,3]) -
      vev hT (l ∘ ![0,2]) (f ∘ ![0,2]) * vev hT (l ∘ ![1,3]) (f ∘ ![1,3]) + vev hT (l ∘ ![0,3]) (f ∘ ![0,3]) * vev hT (l ∘ ![1,2]) (f ∘ ![1,2])) :
    ∀ z ∈ tube 4, defect T l z = 0 := by
  refine tube_zero (defect_holomorphic hT l) fun f _ => ?_
  have b := hT.boundary l f
  have b1 := boundary_split hT l pairs_0123 spaced_01 spaced_23 f
  have b2 := boundary_split hT l pairs_0213 spaced_02 spaced_13 f
  have b3 := boundary_split hT l pairs_0312 spaced_03 spaced_12 f
  have lim := ((b.2.sub b1.2).add b2.2).sub b3.2
  have z0 : ⟪T.vacuum, (T.word (List.ofFn fun j => (l j, f j)) ⟨T.vacuum, hT.vacuum_mem⟩ : T.H)⟫_ℂ = vev hT l f := rfl
  rw [z0, h f] at lim
  refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_) (lim.trans (le_of_eq (congrArg 𝓝 (by ring))))
  have i := b.1 ε hε
  have i1 := b1.1 ε hε
  have i2 := b2.1 ε hε
  have i3 := b3.1 ε hε
  refine (integral_four i i1 i2 i3).symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [defect]; ring

/-- **The third clause.** A Euclidean four-point function that is not given by the pairings leads to one in real time. -/
theorem wick (hT : IsWightman T) (hw : WickDefect T) : ∃ (l : Fin 4 → Field) (f : Fin 4 → Test), (∀ j, (l j).fermionic) ∧
    vev hT l f ≠ vev hT (l ∘ ![0,1]) (f ∘ ![0,1]) * vev hT (l ∘ ![2,3]) (f ∘ ![2,3]) -
      vev hT (l ∘ ![0,2]) (f ∘ ![0,2]) * vev hT (l ∘ ![1,3]) (f ∘ ![1,3]) + vev hT (l ∘ ![0,3]) (f ∘ ![0,3]) * vev hT (l ∘ ![1,2]) (f ∘ ![1,2]) := by
  obtain ⟨l, f, hl, hf, hne⟩ := hw
  by_contra hno
  push Not at hno
  have z := defect_zero hT l fun g => hno l g hl
  have hc : ∀ j, HasCompactSupport (f j) := fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · exact (hf 0 1 (by decide)).1
    · exact (hf 0 j (Fin.pos_iff_ne_zero.mpr hj)).2.1
  have ho : ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), y 3 < x 3 := fun i j ij => (hf i j ij).2.2
  have p : ∀ s : Fin 2 → Fin 4, StrictMono s → ContinuousOn (part T l s) (tube 4) := fun s hs => (part_holomorphic hT l hs).continuousOn
  set c := ∏ j, timeFactor (l j) with hcdef
  have i := euclid_integrable (hT.analytic l).continuousOn hc ho c
  have i1 := euclid_integrable (F := fun z => part T l ![0,1] z * part T l ![2,3] z) ((p ![0,1] (by decide)).mul (p ![2,3] (by decide))) hc ho c
  have i2 := euclid_integrable (F := fun z => part T l ![0,2] z * part T l ![1,3] z) ((p ![0,2] (by decide)).mul (p ![1,3] (by decide))) hc ho c
  have i3 := euclid_integrable (F := fun z => part T l ![0,3] z * part T l ![1,2] z) ((p ![0,3] (by decide)).mul (p ![1,2] (by decide))) hc ho c
  have e : ∫ y : Fin 4 → Space, (∏ j, f j (y j)) * c * defect T l (euclidean y) = 0 := by
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
    by_cases hy : y ∈ Set.pi univ fun j => tsupport (f j)
    · simp only [z _ (euclidean_mem fun i j ij => ho i j ij _ (hy i (mem_univ i)) _ (hy j (mem_univ j))), mul_zero]
    · simp only [prod_eq_zero f hy, zero_mul]
  have e' : (fun y : Fin 4 → Space => (∏ j, f j (y j)) * c * defect T l (euclidean y)) = fun y =>
      (((∏ j, f j (y j)) * c * T.continued l (euclidean y) - (∏ j, f j (y j)) * c * (part T l ![0,1] (euclidean y) * part T l ![2,3] (euclidean y))) +
        (∏ j, f j (y j)) * c * (part T l ![0,2] (euclidean y) * part T l ![1,3] (euclidean y))) -
        (∏ j, f j (y j)) * c * (part T l ![0,3] (euclidean y) * part T l ![1,2] (euclidean y)) := by
    funext y; simp only [defect]; ring
  rw [e', integral_four i i1 i2 i3, euclid_split l pairs_0123, euclid_split l pairs_0213,
    euclid_split l pairs_0312] at e
  have id4 : (![0,1,2,3] : Fin 4 → Fin 4) = id := by decide
  apply hne
  show T.schwinger (l ∘ ![0,1,2,3]) (fun y => ∏ j, f (![0,1,2,3] j) (y j)) = _
  rw [id4]
  have q : T.schwinger (l ∘ id) (fun y => ∏ j, f (id j) (y j)) = ∫ y : Fin 4 → Space, (∏ j, f j (y j)) * c * T.continued l (euclidean y) := rfl
  rw [q]
  linear_combination e

/-! ## Two fields -/

theorem spaced_0 : Spaced (n:=2) ![0] := ⟨1, by norm_num, 1, fun i => by fin_cases i; norm_num⟩
theorem spaced_1 : Spaced (n:=2) ![1] := ⟨1, by norm_num, 0, fun i => by fin_cases i; norm_num⟩
theorem pair_01 : Function.Bijective (Sum.elim ![0] ![1] : Fin 1 ⊕ Fin 1 → Fin 2) := by decide

/-- The labels of the bilinear and its adjoint. -/
def two : Fin 2 → Field := ![.bilinear false,.bilinear true]

theorem two_0 : two ∘ ![0] = ![.bilinear false] := by funext i; fin_cases i; rfl
theorem two_1 : two ∘ ![1] = ![.bilinear true] := by funext i; fin_cases i; rfl

/-- The dilated test function. -/
theorem exists_dilate (f : Test) {r : ℝ} (hr : 0 < r) : ∃ f' : Test, ∀ x, f' (r • x) = f x := by
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r hr.ne')⁻¹ : Space ≃L[ℝ] Space) f, fun x => ?_⟩
  show f ((Units.mk0 r hr.ne')⁻¹ • (r • x)) = f x
  rw [Units.smul_def, smul_smul]
  simp [hr.ne']

/-- A dilate of a function with compact support has compact support, and its points are the dilated ones. -/
theorem dilate_support {f f' : Test} {r : ℝ} (hr : 0 < r) (h : ∀ x, f' (r • x) = f x) {x : Space} (hx : x ∈ tsupport f') : r⁻¹ • x ∈ tsupport f := by
  have e : (f' : Space → ℂ) = f ∘ fun x => r⁻¹ • x := by funext y; simp [← h, smul_smul, hr.ne']
  rw [e] at hx
  exact tsupport_comp_subset_preimage _ (continuous_const_smul _) hx

theorem dilate_separated {f g f' g' : Test} {r : ℝ} (hr : 0 < r) (hf : ∀ x, f' (r • x) = f x) (hg : ∀ x, g' (r • x) = g x)
    (h : Separated f g) : Separated f' g' := by
  have c : ∀ {f f' : Test}, (∀ x, f' (r • x) = f x) → HasCompactSupport f → HasCompactSupport f' := by
    intro f f' h hc
    have e : (f' : Space → ℂ) = f ∘ Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne') := by funext y; simp [← h, smul_smul, hr.ne']
    rw [e]; exact hc.comp_homeomorph _
  refine ⟨c hf h.1, c hg h.2.1, fun x hx y hy => ?_⟩
  have := h.2.2 _ (dilate_support hr hf hx) _ (dilate_support hr hg hy)
  simp only [PiLp.smul_apply, smul_eq_mul] at this
  exact lt_of_mul_lt_mul_left this (inv_pos.mpr hr).le

/-- If the two-point function vanishes in real time, then it vanishes at Euclidean points. -/
theorem euclideanTwoPoint_zero (hT : IsWightman T) (h : ∀ f g, T.twoPoint (vac hT) f g = 0) {f g : Test} (hs : Separated f g) :
    euclideanTwoPoint T f g = 0 := by
  have hD : DifferentiableOn ℂ (fun z => T.continued two z - part T two ![0] z * part T two ![1] z) (tube 2) :=
    (hT.analytic two).sub ((part_holomorphic hT two (by decide)).mul (part_holomorphic hT two (by decide)))
  have z := tube_zero hD fun k _ => by
    have b := hT.boundary two k
    have b1 := boundary_split hT two pair_01 spaced_0 spaced_1 k
    have lim := b.2.sub b1.2
    have z0 : ⟪T.vacuum, (T.word (List.ofFn fun j => (two j, k j)) ⟨T.vacuum, hT.vacuum_mem⟩ : T.H)⟫_ℂ -
        vev hT (two ∘ ![0]) (k ∘ ![0]) * vev hT (two ∘ ![1]) (k ∘ ![1]) = 0 := h (k 0) (k 1)
    rw [z0] at lim
    refine lim.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    rw [← integral_sub (b.1 ε hε) (b1.1 ε hε)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [mul_sub])
  have hc : ∀ j, HasCompactSupport ((![f,g] : Fin 2 → Test) j) := by
    intro j; fin_cases j
    exacts [hs.1, hs.2.1]
  have ho : ∀ i j, i < j → ∀ x ∈ tsupport ((![f,g] : Fin 2 → Test) i), ∀ y ∈ tsupport ((![f,g] : Fin 2 → Test) j), y 3 < x 3 := by
    intro i j ij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by revert i j; decide
    exact hs.2.2
  have i := euclid_integrable (hT.analytic two).continuousOn hc ho (∏ j, timeFactor (two j))
  have i1 := euclid_integrable (F := fun z => part T two ![0] z * part T two ![1] z) ((part_holomorphic hT two (s := ![0]) (by decide)).continuousOn.mul
    (part_holomorphic hT two (s := ![1]) (by decide)).continuousOn) hc ho (∏ j, timeFactor (two j))
  have e := integral_sub i i1
  rw [euclid_split two pair_01] at e
  have e0 : ∫ y : Fin 2 → Space, ((∏ j, (![f,g] : Fin 2 → Test) j (y j)) * (∏ j, timeFactor (two j)) * T.continued two (euclidean y) -
      (∏ j, (![f,g] : Fin 2 → Test) j (y j)) * (∏ j, timeFactor (two j)) * (part T two ![0] (euclidean y) * part T two ![1] (euclidean y))) = 0 := by
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
    by_cases hy : y ∈ Set.pi univ fun j => tsupport ((![f,g] : Fin 2 → Test) j)
    · have := z _ (euclidean_mem fun i j ij => ho i j ij _ (hy i (mem_univ i)) _ (hy j (mem_univ j)))
      simp only [← mul_sub, this, mul_zero]
    · simp only [prod_eq_zero _ hy, zero_mul, sub_zero]
  have q : T.schwinger ![.bilinear false,.bilinear true] (fun y => f (y 0) * g (y 1)) =
      ∫ y : Fin 2 → Space, (∏ j, (![f,g] : Fin 2 → Test) j (y j)) * (∏ j, timeFactor (two j)) * T.continued two (euclidean y) := by
    simp only [QuantumTheory.schwinger, Fin.prod_univ_two]; rfl
  have q0 : T.schwinger ![.bilinear false] (fun y => f (y 0)) = T.schwinger (two ∘ ![0]) (fun y => ∏ i, (![f,g] : Fin 2 → Test) (![0] i) (y i)) := by
    rw [two_0]; congr 1; funext y; simp
  have q1 : T.schwinger ![.bilinear true] (fun y => g (y 0)) = T.schwinger (two ∘ ![1]) (fun y => ∏ i, (![f,g] : Fin 2 → Test) (![1] i) (y i)) := by
    rw [two_1]; congr 1; funext y; simp
  rw [euclideanTwoPoint, q, q0, q1, ← e]
  exact e0

/-- **The first clause.** The two-point function of the bilinear is not zero. -/
theorem twoPoint_ne_zero (hT : IsWightman T) (h : LogarithmicTwoPoint T) : ∃ f g, T.twoPoint (vac hT) f g ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨r, L, hr, -, ⟨f, g, hs, hL⟩, lim⟩ := h
  choose f' hf' using fun n => exists_dilate f (hr n)
  choose g' hg' using fun n => exists_dilate g (hr n)
  have l := lim f g f' g' hs hf' hg'
  simp only [fun n => euclideanTwoPoint_zero hT hno (dilate_separated (hr n) (hf' n) (hg' n) hs), mul_zero] at l
  exact hL (tendsto_nhds_unique l tendsto_const_nhds)

/-! ## The statement -/

/-- **Interaction from Euclidean data**, if the scaling of the two-point function in real time follows. -/
theorem interaction_of_scaling
    (h : ∀ T : QuantumTheory, IsWightman T → LogarithmicTwoPoint T → ∀ Ω : T.domain, (Ω:T.H) = T.vacuum →
      ¬ ∃ (d : ℝ) (L : 𝓢(Space,ℂ) → 𝓢(Space,ℂ) → ℂ), (∃ f g, L f g ≠ 0) ∧ ∀ (f g : 𝓢(Space,ℂ)) (f' g' : ℝ → 𝓢(Space,ℂ)),
        (∀ s > 0, ∀ x, f' s (s • x) = f x) → (∀ s > 0, ∀ x, g' s (s • x) = g x) →
          Tendsto (fun s => (s ^ (-d) : ℝ) * T.twoPoint Ω (f' s) (g' s)) (𝓝[>] 0) (𝓝 (L f g))) :
    InteractionFromEuclidean := by
  intro T hT hl hw Ω hΩ
  obtain rfl : Ω = vac hT := Subtype.ext hΩ
  refine ⟨twoPoint_ne_zero hT hl, h T hT hl _ rfl, ?_⟩
  obtain ⟨l, f, hf, hne⟩ := wick hT hw
  exact ⟨l, f, hf, hne⟩

end
end TargetReconstruction.Wick
