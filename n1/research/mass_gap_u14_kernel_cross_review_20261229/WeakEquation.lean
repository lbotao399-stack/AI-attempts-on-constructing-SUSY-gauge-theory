import WeakRegularity

/-! # Weak solutions of first order elliptic systems are smooth -/
noncomputable section
set_option linter.unusedSectionVars false
namespace XuGap.WeakRegularity
open MeasureTheory Filter Topology Set Real
open scoped FourierTransform SchwartzMap ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

section equation
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  (G : E →L[ℝ] V →L[ℂ] V) (M : E → V →L[ℂ] V) (u : E → V)

/-- The first order equation tested on smooth functions of compact support. -/
def WeakSolution : Prop := ∀ ψ : E → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
  ∫ x, ((∑ i, fderiv ℝ ψ x (b i) • G (b i) (u x)) + ψ x • M x (u x)) = 0

/-- The coefficient produced by a cutoff in the localized equation. -/
def cutoffCoefficient (χ : E → ℂ) (x : E) : V →L[ℂ] V :=
  (∑ i, fderiv ℝ χ x (b i) • G (b i)) + χ x • M x

theorem complex_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E → ℂ}
    {g : E → W} (h : ContDiff ℝ ∞ f) (k : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun x => f x • g x) :=
  (((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W).contDiff).comp h).clm_apply k

variable {b G M u}
theorem coefficient_smooth (hM : ContDiff ℝ ∞ M) {χ : E → ℂ} (h : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (cutoffCoefficient b G M χ) := by
  refine ContDiff.add (ContDiff.sum fun i _ => ?_) (complex_smul h hM)
  have a : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x (b i)) :=
    (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  exact complex_smul a contDiff_const

theorem coefficient_compact {χ : E → ℂ} (h : HasCompactSupport χ) :
    HasCompactSupport (cutoffCoefficient b G M χ) := by
  refine h.mono' ?_
  intro x hx
  by_contra k
  apply hx
  have a : fderiv ℝ χ x = 0 := fderiv_of_not_mem_tsupport ℝ k
  have c : χ x = 0 := image_eq_zero_of_nmem_tsupport k
  simp [cutoffCoefficient,a,c]

theorem local_integrable_smul (hu : LocallyIntegrable u volume) {χ : E → ℂ}
    (h : Continuous χ) (k : HasCompactSupport χ) : Integrable (fun x => χ x • u x) :=
  by
  obtain ⟨B,hB⟩ := h.bounded_above_of_compact_support k
  have i : IntegrableOn u (tsupport χ) volume := hu.integrableOn_isCompact k.isCompact
  have j : IntegrableOn (fun x => χ x • u x) (tsupport χ) volume :=
    (i.norm.const_mul B).mono' (h.aestronglyMeasurable.smul i.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  exact (integrableOn_iff_integrable_of_support_subset fun x hx =>
    subset_tsupport χ fun z => hx (by simp only [z,zero_smul])).mp j

set_option maxHeartbeats 1000000 in
/-- The equation after a Fourier transform. -/
theorem symbol_identity (hu : LocallyIntegrable u volume) (hM : ContDiff ℝ ∞ M)
    (W : WeakSolution b G M u) {χ η : E → ℂ} (h : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ)
    (hη : ContDiff ℝ ∞ η) (kη : HasCompactSupport η) (one : ∀ x ∈ tsupport χ, η x = 1) (p : E) :
    (2*π*Complex.I) • G p (𝓕 (fun x => χ x • u x) p) =
      𝓕 (fun x => cutoffCoefficient b G M χ x (η x • u x)) p := by
  let e (x : E) : ℂ := 𝐞 (-⟪x,p⟫)
  have de (x : E) : HasFDerivAt e ((-(2*π*Complex.I)*e x) • 
      (Complex.ofRealCLM.comp (innerSL ℝ p))) x := by
    have a : HasFDerivAt (fun x : E => -⟪x,p⟫) (-(innerSL ℝ p)) x := by
      have r := ((innerSL ℝ p).hasFDerivAt (x:=x)).neg
      refine r.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      change -⟪y,p⟫ = -⟪p,y⟫
      rw [real_inner_comm]
    have r := (Real.hasDerivAt_fourierChar (-⟪x,p⟫)).hasFDerivAt.comp x a
    refine r.congr_fderiv ?_
    ext y
    simp [e]
    ring
  have se : ContDiff ℝ ∞ e := by
    have a : ContDiff ℝ ∞ (fun x : E => -⟪x,p⟫) := (contDiff_id.inner ℝ contDiff_const).neg
    have c : ContDiff ℝ ∞ (fun t : ℝ => (𝐞 t : ℂ)) := by
      have r : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp ((2*π*t : ℝ) * Complex.I)) :=
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp
      exact r
    exact c.comp a
  have w := W (fun x => χ x*e x) (h.mul se) k.mul_right
  have point (x : E) : (∑ i, fderiv ℝ (fun x => χ x*e x) x (b i) • G (b i) (u x)) +
      (χ x*e x) • M x (u x) = e x • cutoffCoefficient b G M χ x (η x • u x) -
        (2*π*Complex.I) • G p (e x • χ x • u x) := by
    have d : HasFDerivAt (fun x => χ x*e x) _ x :=
      ((h.differentiable (by simp)).differentiableAt (x:=x)).hasFDerivAt.mul (de x)
    have key : cutoffCoefficient b G M χ x (η x • u x) = cutoffCoefficient b G M χ x (u x) := by
      by_cases hx : x ∈ tsupport χ
      · rw [one x hx,one_smul]
      have a : cutoffCoefficient b G M χ x = 0 := by
        have r : fderiv ℝ χ x = 0 := fderiv_of_not_mem_tsupport ℝ hx
        have c : χ x = 0 := image_eq_zero_of_nmem_tsupport hx
        simp [cutoffCoefficient,r,c]
      simp [a]
    have basis (y : V) : G p y = ∑ i, (⟪p,b i⟫ : ℂ) • G (b i) y := by
      conv_lhs => rw [← b.sum_repr p]
      simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,b.repr_apply_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm]
      exact (Complex.coe_smul _ _).symm
    rw [key,d.fderiv,basis]
    simp only [cutoffCoefficient,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply,
      Complex.ofRealCLM_apply,map_smul,smul_add,Finset.smul_sum,smul_smul,smul_eq_mul,add_smul,
      Finset.sum_add_distrib]
    rw [mul_comm (χ x) (e x)]
    have q : (∑ i, (χ x*(-(2*π*Complex.I)*e x)*(⟪p,b i⟫:ℂ)) • G (b i) (u x)) =
        -∑ i, (2*π*Complex.I*((⟪p,b i⟫:ℂ)*(e x*χ x))) • G (b i) (u x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← neg_smul]
      congr 1
      ring
    rw [q]
    abel
  have cu (θ : E → ℂ) (hθ : ContDiff ℝ ∞ θ) (kθ : HasCompactSupport θ) :
      Integrable (fun x => θ x • u x) := local_integrable_smul hu hθ.continuous kθ
  have A : Integrable (fun x => cutoffCoefficient b G M χ x (η x • u x)) :=
    ((decay_zero (cu η hη kη)).mul (coefficient_smooth hM h) (coefficient_compact k)).1
  have A' : Integrable (fun x => e x • cutoffCoefficient b G M χ x (η x • u x)) :=
    (Real.fourierIntegral_convergent_iff p).mpr A
  have B' : Integrable (fun x => e x • χ x • u x) :=
    (Real.fourierIntegral_convergent_iff p).mpr (cu χ h k)
  have L := (2*π*Complex.I) • G p
  have w' : ∫ x, (e x • cutoffCoefficient b G M χ x (η x • u x) -
      ((2*π*Complex.I) • G p) (e x • χ x • u x)) = 0 :=
    (integral_congr_ae (Eventually.of_forall fun x => (point x).symm)).trans w
  rw [integral_sub A' (((2*π*Complex.I) • G p).integrable_comp B'),
    ContinuousLinearMap.integral_comp_comm _ B',sub_eq_zero] at w'
  exact w'.symm

/-- One use of the equation gains one power. -/
theorem decay_step {κ : ℝ} (hκ : 0 < κ) (ell : ∀ p v, κ*‖p‖*‖v‖ ≤ ‖G p v‖)
    (hu : LocallyIntegrable u volume) (hM : ContDiff ℝ ∞ M) (W : WeakSolution b G M u)
    {χ η : E → ℂ} (h : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ)
    (hη : ContDiff ℝ ∞ η) (kη : HasCompactSupport η) (one : ∀ x ∈ tsupport χ, η x = 1)
    {n : ℕ} (d : Decay n (fun x => η x • u x)) : Decay (n+1) (fun x => χ x • u x) := by
  obtain ⟨_,C,hC⟩ := d.mul (coefficient_smooth (b:=b) (G:=G) hM h) (coefficient_compact k)
  have e : (fun x => χ x • u x) =
      fun x => (χ x • ContinuousLinearMap.id ℂ V) (η x • u x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · simp [one x hx]
    simp [image_eq_zero_of_nmem_tsupport hx]
  have a : Decay n (fun x => χ x • u x) := by
    rw [e]
    exact d.mul (complex_smul h contDiff_const) k.smul_right
  obtain ⟨i,D,hD⟩ := a
  refine ⟨i,D+C/(2*π*κ),fun p => ?_⟩
  have s := symbol_identity hu hM W h k hη kη one p
  have t : 2*π*(κ*‖p‖*‖𝓕 (fun x => χ x • u x) p‖) ≤
      ‖𝓕 (fun x => cutoffCoefficient b G M χ x (η x • u x)) p‖ := by
    rw [← s,norm_smul]
    have r : ‖(2*π*Complex.I : ℂ)‖ = 2*π := by
      simp [abs_of_pos Real.pi_pos]
    rw [r]
    exact mul_le_mul_of_nonneg_left (ell _ _) (by positivity)
  have q : (1+‖p‖)^n*(‖p‖*‖𝓕 (fun x => χ x • u x) p‖) ≤ C/(2*π*κ) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (1+‖p‖)^n*(2*π*(κ*‖p‖*‖𝓕 (fun x => χ x • u x) p‖)) := by ring
      _ ≤ (1+‖p‖)^n*‖𝓕 (fun x => cutoffCoefficient b G M χ x (η x • u x)) p‖ := by gcongr
      _ ≤ C := hC p
  calc
    _ = (1+‖p‖)^n*‖𝓕 (fun x => χ x • u x) p‖ +
        (1+‖p‖)^n*(‖p‖*‖𝓕 (fun x => χ x • u x) p‖) := by ring
    _ ≤ _ := add_le_add (hD p) q

/-- A smooth cutoff of compact support equal to one on a given compact set. -/
theorem exists_cutoff {K : Set E} (h : IsCompact K) :
    ∃ η : E → ℂ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∀ x ∈ K, η x = 1 := by
  obtain ⟨R,hR⟩ := h.isBounded.subset_closedBall 0
  let f : ContDiffBump (0:E) := ⟨|R|+1,|R|+2,by positivity,by linarith⟩
  refine ⟨fun x => f x,Complex.ofRealCLM.contDiff.comp f.contDiff,
    f.hasCompactSupport.comp_left (g:=fun r : ℝ => (r:ℂ)) Complex.ofReal_zero,fun x hx => ?_⟩
  have a : f x = 1 := f.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall ((le_abs_self R).trans
      (show |R| ≤ |R|+1 by linarith)) (hR hx))
  simp [a]

theorem decay_all {κ : ℝ} (hκ : 0 < κ) (ell : ∀ p v, κ*‖p‖*‖v‖ ≤ ‖G p v‖)
    (hu : LocallyIntegrable u volume) (hM : ContDiff ℝ ∞ M) (W : WeakSolution b G M u) (n : ℕ) :
    ∀ χ : E → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → Decay n (fun x => χ x • u x) := by
  induction n with
  | zero => exact fun χ h k => decay_zero (local_integrable_smul hu h.continuous k)
  | succ n ih =>
    intro χ h k
    obtain ⟨η,a,c,o⟩ := exists_cutoff k.isCompact
    exact decay_step hκ ell hu hM W h k a c o (ih η a c)

/-- A locally integrable weak solution of a first order elliptic system with
constant principal part and smooth zero order part has a smooth representative. -/
theorem weak_regularity {κ : ℝ} (hκ : 0 < κ) (ell : ∀ p v, κ*‖p‖*‖v‖ ≤ ‖G p v‖)
    (hu : LocallyIntegrable u volume) (hM : ContDiff ℝ ∞ M) (W : WeakSolution b G M u) :
    ∃ g : E → V, ContDiff ℝ ∞ g ∧ u =ᵐ[volume] g := by
  choose η a c o using fun n : ℕ => exists_cutoff (isCompact_closedBall (0:E) (n+1))
  choose g s r using fun n => smooth_representative
    (fun k => decay_all hκ ell hu hM W k (η n) (a n) (c n))
  have same {m n : ℕ} (h : m ≤ n) : EqOn (g m) (g n) (Metric.ball 0 (m+1)) := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ Metric.isOpen_ball
      (s m).continuous.continuousOn (s n).continuous.continuousOn
    filter_upwards [ae_restrict_of_ae (r m),ae_restrict_of_ae (r n),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x p q hx
    have hm := Metric.ball_subset_closedBall hx
    have hn : x ∈ Metric.closedBall (0:E) (n+1) :=
      Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.succ_le_succ h) hm
    rw [← p,← q,o m x hm,o n x hn]
  have eq (n : ℕ) {y : E} (hy : y ∈ Metric.ball (0:E) (n+1)) : g ⌈‖y‖⌉₊ y = g n y := by
    have t : y ∈ Metric.ball (0:E) (⌈‖y‖⌉₊+1) := by
      rw [mem_ball_zero_iff]
      exact (Nat.le_ceil _).trans_lt (lt_add_one _)
    rcases le_total ⌈‖y‖⌉₊ n with h | h
    · exact same h t
    exact (same h hy).symm
  refine ⟨fun x => g ⌈‖x‖⌉₊ x,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · refine (s ⌈‖x‖⌉₊).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0:E) (⌈‖x‖⌉₊+1) by
      rw [mem_ball_zero_iff]
      exact (Nat.le_ceil _).trans_lt (lt_add_one _))] with y hy
    exact eq _ hy
  filter_upwards [ae_all_iff.mpr r] with x hx
  have t : x ∈ Metric.closedBall (0:E) (⌈‖x‖⌉₊+1) := by
    rw [mem_closedBall_zero_iff]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have q := hx ⌈‖x‖⌉₊
  rwa [o _ x t,one_smul] at q

end equation

#print axioms XuGap.WeakRegularity.symbol_identity
#print axioms XuGap.WeakRegularity.decay_all
#print axioms XuGap.WeakRegularity.weak_regularity
end XuGap.WeakRegularity
end
