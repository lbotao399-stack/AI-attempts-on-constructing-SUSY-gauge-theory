import WeakEquation

/-! # Smooth weak solutions are strong, and weak equations are local -/
noncomputable section
set_option linter.unusedSectionVars false
namespace XuGap.WeakRegularity
open MeasureTheory Filter Topology Set Real
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E}
  {G : E →L[ℝ] V →L[ℂ] V} {M : E → V →L[ℂ] V} {u : E → V}

theorem compact_smul_integrable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {ψ : E → ℂ} {g : E → W} (h : Continuous ψ) (c : HasCompactSupport ψ) (k : Continuous g) :
    Integrable (fun x => ψ x • g x) :=
  (h.smul k).integrable_of_hasCompactSupport (c.smul_right)

theorem strong_of_weak {g : E → V} (hg : ContDiff ℝ ∞ g) (hM : ContDiff ℝ ∞ M)
    (W : WeakSolution b G M g) (x : E) :
    ∑ i, G (b i) (fderiv ℝ g x (b i)) = M x (g x) := by
  have dg (i : ι) : ContDiff ℝ ∞ (fun x => fderiv ℝ g x (b i)) :=
    (hg.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  let R (i : ι) : V →L[ℝ] V := (G (b i)).restrictScalars ℝ
  have cs : Continuous (fun x => ∑ i, G (b i) (fderiv ℝ g x (b i))) :=
    continuous_finset_sum _ fun i _ => (G (b i)).continuous.comp (dg i).continuous
  have cm : Continuous (fun x => M x (g x)) := hM.continuous.clm_apply hg.continuous
  have key : ∀ᵐ x : E, M x (g x) - ∑ i, G (b i) (fderiv ℝ g x (b i)) = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (cm.sub cs).locallyIntegrable
    intro φ hφ cφ
    let ψ : E → ℂ := fun x => (φ x : ℂ)
    have sψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hφ
    have cψ : HasCompactSupport ψ := cφ.comp_left (g:=fun r : ℝ => (r:ℂ)) Complex.ofReal_zero
    have dψ (i : ι) : Continuous (fun x => fderiv ℝ ψ x (b i)) :=
      ((sψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    have kψ (i : ι) : HasCompactSupport (fun x => fderiv ℝ ψ x (b i)) := cψ.fderiv_apply ℝ (b i)
    have hR (i : ι) : ContDiff ℝ ∞ (fun x => G (b i) (g x)) := (R i).contDiff.comp hg
    have eR (i : ι) (x : E) : fderiv ℝ (fun x => G (b i) (g x)) x (b i) =
        G (b i) (fderiv ℝ g x (b i)) := by
      have a := ((R i).hasFDerivAt.comp x ((hg.differentiable (by simp)) x).hasFDerivAt).fderiv
      change fderiv ℝ (R i ∘ g) x (b i) = _
      rw [a]
      rfl
    have cR (i : ι) : Continuous (fun x => G (b i) (fderiv ℝ g x (b i))) :=
      (G (b i)).continuous.comp (dg i).continuous
    have part (i : ι) : ∫ x, fderiv ℝ ψ x (b i) • G (b i) (g x) =
        -∫ x, ψ x • G (b i) (fderiv ℝ g x (b i)) := by
      have a := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜:=ℂ) (v:=b i)
        (f:=ψ) (g:=fun x => G (b i) (g x)) (μ:=volume)
        (compact_smul_integrable (dψ i) (kψ i) (hR i).continuous)
        (by simp only [eR]; exact compact_smul_integrable sψ.continuous cψ (cR i))
        (compact_smul_integrable sψ.continuous cψ (hR i).continuous)
        (sψ.differentiable (by simp)) ((hR i).differentiable (by simp))
      simp only [eR] at a
      rw [a,neg_neg]
    have w := W ψ sψ cψ
    rw [integral_add (integrable_finset_sum _ fun i _ =>
        compact_smul_integrable (dψ i) (kψ i) (hR i).continuous)
      (compact_smul_integrable sψ.continuous cψ cm),
      integral_finset_sum _ fun i _ =>
        compact_smul_integrable (dψ i) (kψ i) (hR i).continuous] at w
    simp only [part] at w
    have e : (fun x => φ x • (M x (g x) - ∑ i, G (b i) (fderiv ℝ g x (b i)))) =
        fun x => ψ x • M x (g x) - ∑ i, ψ x • G (b i) (fderiv ℝ g x (b i)) := by
      funext x
      rw [← Finset.smul_sum,← smul_sub]
      exact (Complex.coe_smul (φ x) _).symm
    rw [e,integral_sub (compact_smul_integrable sψ.continuous cψ cm)
      (integrable_finset_sum _ fun i _ => compact_smul_integrable sψ.continuous cψ (cR i)),
      integral_finset_sum _ fun i _ => compact_smul_integrable sψ.continuous cψ (cR i)]
    rw [Finset.sum_neg_distrib] at w
    rw [sub_eq_add_neg,add_comm]
    exact w
  have z := (Continuous.ae_eq_iff_eq volume (cm.sub cs) continuous_const).mp key
  exact (sub_eq_zero.mp (congrFun z x)).symm

theorem apply_integrable {K : E → V →L[ℂ] V} (hu : LocallyIntegrable u volume)
    (h : Continuous K) (k : HasCompactSupport K) : Integrable (fun x => K x (u x)) := by
  obtain ⟨B,hB⟩ := h.bounded_above_of_compact_support k
  have i : IntegrableOn u (tsupport K) volume := hu.integrableOn_isCompact k.isCompact
  have j : IntegrableOn (fun x => K x (u x)) (tsupport K) volume :=
    (i.norm.const_mul B).mono'
      ((ContinuousLinearMap.apply ℂ V).flip.aestronglyMeasurable_comp₂
        h.aestronglyMeasurable i.aestronglyMeasurable)
      (Eventually.of_forall fun x => (K x).le_of_opNorm_le (hB x) _)
  exact (integrableOn_iff_integrable_of_support_subset fun x hx =>
    subset_tsupport K fun z => hx (by simp only [z,ContinuousLinearMap.zero_apply])).mp j

/-- A weak equation tested near each point holds against every compact test. -/
theorem weak_local (hu : LocallyIntegrable u volume) (hM : ContDiff ℝ ∞ M)
    (U : E → Set E) (ho : ∀ y, IsOpen (U y)) (hU : ∀ y, y ∈ U y)
    (W : ∀ y, ∀ ψ : E → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U y →
      ∫ x, ((∑ i, fderiv ℝ ψ x (b i) • G (b i) (u x)) + ψ x • M x (u x)) = 0) :
    WeakSolution b G M u := by
  intro ψ sψ cψ
  obtain ⟨t,ht⟩ := cψ.isCompact.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hU x⟩)
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E)
    (isClosed_tsupport ψ) (fun y : t => U y) (fun y => ho y)
    (ht.trans (by simp [iUnion_subtype]))
  let q (y : t) : E → ℂ := fun x => (p y x : ℂ) * ψ x
  have sq (y : t) : ContDiff ℝ ∞ (q y) :=
    (Complex.ofRealCLM.contDiff.comp (p y).contMDiff.contDiff).mul sψ
  have cq (y : t) : HasCompactSupport (q y) := cψ.mul_left
  have tq (y : t) : tsupport (q y) ⊆ U y := by
    refine (closure_mono ?_).trans (hp y)
    intro x hx z
    exact hx (by simp only [q,z,Complex.ofReal_zero,zero_mul])
  have e : ψ = fun x => ∑ y, q y x := by
    funext x
    by_cases h : x ∈ tsupport ψ
    · have s := p.sum_eq_one h
      rw [finsum_eq_sum_of_fintype] at s
      simp only [q,← Finset.sum_mul,← Complex.ofReal_sum,s,Complex.ofReal_one,one_mul]
    · simp [q,image_eq_zero_of_nmem_tsupport h]
  have form (χ : E → ℂ) (x : E) : (∑ i, fderiv ℝ χ x (b i) • G (b i) (u x)) + χ x • M x (u x) =
      cutoffCoefficient b G M χ x (u x) := by
    simp [cutoffCoefficient,ContinuousLinearMap.sum_apply]
  have split (x : E) : cutoffCoefficient b G M ψ x = ∑ y, cutoffCoefficient b G M (q y) x := by
    have d : fderiv ℝ ψ x = ∑ y, fderiv ℝ (q y) x := by
      conv_lhs => rw [e]
      exact fderiv_sum fun y _ => ((sq y).differentiable (by simp)) x
    have v : ψ x = ∑ y, q y x := congrFun e x
    simp only [cutoffCoefficient,d,v,Finset.sum_add_distrib,ContinuousLinearMap.sum_apply,
      Finset.sum_smul]
    rw [Finset.sum_comm]
  simp only [form,split,ContinuousLinearMap.sum_apply]
  rw [integral_finset_sum _ fun y _ => apply_integrable hu
    (coefficient_smooth hM (sq y)).continuous (coefficient_compact (cq y))]
  refine Finset.sum_eq_zero fun y _ => ?_
  have a := W y (q y) (sq y) (cq y) (tq y)
  simpa only [form] using a

end XuGap.WeakRegularity
end
#print axioms XuGap.WeakRegularity.strong_of_weak
#print axioms XuGap.WeakRegularity.weak_local
