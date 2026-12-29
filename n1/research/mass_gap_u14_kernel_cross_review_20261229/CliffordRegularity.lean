import CellUnfold
import WeakStrong

/-! # Clifford systems with smooth skew zero order part, tested on small sets -/
noncomputable section
namespace XuGap.MagneticKernel
open scoped InnerProductSpace BigOperators ContDiff Topology
set_option linter.unusedSectionVars false

open Set MeasureTheory Filter
open XuGap.WeakRegularity

theorem real_linear {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (f : W →+ W') (h : Continuous f) (r : ℝ) (w : W) :
    f (r • w) = r • f w := map_real_smul f h r w

/-- A normed group has at most one real normed structure. -/
theorem real_unique {W : Type*} [NormedAddCommGroup W] (a b : NormedSpace ℝ W) : a = b := by
  have m : a.toModule = b.toModule := Module.ext' _ _ fun r w =>
    @real_linear W W _ a _ b (AddMonoidHom.id W) continuous_id r w
  cases a
  cases b
  congr

theorem real_bridge {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] (a b : NormedSpace ℝ W) {n : WithTop ℕ∞} {f : X → W}
    (h : @ContDiff ℝ _ X _ _ W _ a n f) : @ContDiff ℝ _ X _ _ W _ b n f := by
  obtain rfl := real_unique a b
  exact h

theorem real_fderiv {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] (a b : NormedSpace ℝ W) (f : X → W) (x v : X) :
    (@fderiv ℝ _ X _ _ _ W _ a.toModule _ f x) v = (@fderiv ℝ _ X _ _ _ W _ b.toModule _ f x) v := by
  obtain rfl := real_unique a b
  rfl

abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev Point := Fin 4 → ℝ

/-- The coordinates of a Euclidean point. -/
def coords : Space ≃L[ℝ] Point := EuclideanSpace.equiv (Fin 4) ℝ

def frame : OrthonormalBasis (Fin 4) ℝ Space := EuclideanSpace.basisFun (Fin 4) ℝ

theorem coords_frame (i : Fin 4) : coords (frame i) = Pi.single i 1 := by
  funext j
  simp [coords,frame,EuclideanSpace.single_apply,Pi.single_apply]

theorem coords_measure : MeasurePreserving coords volume volume :=
  EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)

theorem coords_back : MeasurePreserving coords.symm volume volume :=
  (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).symm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {γ : Fin 4 → V →L[ℂ] V}

/-- The principal symbol. -/
def symbol (γ : Fin 4 → V →L[ℂ] V) : Space →L[ℝ] V →L[ℂ] V :=
  ∑ i, ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) i).comp
    (coords : Space →L[ℝ] Point)).smulRight (γ i)

theorem symbol_apply (p : Space) (v : V) : symbol γ p v = ∑ i, p i • γ i v := by
  simp only [symbol,ContinuousLinearMap.sum_apply]
  rfl

theorem symbol_frame (i : Fin 4) : symbol γ (frame i) = γ i := by
  ext1 v
  rw [symbol_apply]
  simp [frame,EuclideanSpace.single_apply]

/-- The algebra of four hermitian Clifford generators. -/
structure Clifford (γ : Fin 4 → V →L[ℂ] V) : Prop where
  square : ∀ i v, γ i (γ i v) = v
  anti : ∀ i j, i ≠ j → ∀ v, γ i (γ j v) = -γ j (γ i v)
  hermitian : ∀ i u v, ⟪γ i u,v⟫_ℂ = ⟪u,γ i v⟫_ℂ

theorem symbol_square (c : Clifford γ) (p : Space) (v : V) :
    symbol γ p (symbol γ p v) = (‖p‖^2) • v := by
  have r (i : Fin 4) (c : ℝ) (w : V) : γ i (c • w) = c • γ i w :=
    ((γ i).restrictScalars ℝ).map_smul c w
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [symbol_apply,Fin.sum_univ_four,map_add,r,c.square,Real.norm_eq_abs,sq_abs]
  rw [c.anti 1 0 (by decide),c.anti 2 0 (by decide),c.anti 3 0 (by decide),
    c.anti 2 1 (by decide),c.anti 3 1 (by decide),c.anti 3 2 (by decide)]
  module

theorem symbol_inner (c : Clifford γ) (p : Space) (u v : V) :
    ⟪symbol γ p u,v⟫_ℂ = ⟪u,symbol γ p v⟫_ℂ := by
  simp only [symbol_apply,sum_inner,inner_sum,← Complex.coe_smul,inner_smul_left,
    inner_smul_right,c.hermitian,Complex.conj_ofReal]

theorem symbol_norm (c : Clifford γ) (p : Space) (v : V) : ‖symbol γ p v‖ = ‖p‖*‖v‖ := by
  have a : ‖symbol γ p v‖^2 = (‖p‖*‖v‖)^2 := by
    have b : ⟪symbol γ p v,symbol γ p v⟫_ℂ = ((‖p‖^2:ℝ):ℂ)*⟪v,v⟫_ℂ := by
      rw [symbol_inner c,symbol_square c,← Complex.coe_smul,inner_smul_right]
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at b
    have d : ((‖symbol γ p v‖^2:ℝ):ℂ) = ((‖p‖^2*‖v‖^2:ℝ):ℂ) := by
      push_cast
      simpa using b
    rw [mul_pow]
    exact_mod_cast d
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp a

/-- The equation tested on scalar functions of small support times fixed vectors. -/
def SmallWeak (γ : Fin 4 → V →L[ℂ] V) (Z : Point → V →L[ℂ] V) (u : Point → V) : Prop :=
  ∀ (φ : Point → ℂ) (w : V) (y : Point), ContDiff ℝ ∞ φ →
    tsupport φ ⊆ Metric.ball y (1/4) →
    ∫ x, ⟪u x,(∑ i, fderiv ℝ φ x (Pi.single i 1) • γ i w) + φ x • Z x w⟫_ℂ = 0

variable {Z : Point → V →L[ℂ] V} {u : Point → V}

theorem pull_integrable (l : LocallyIntegrable u volume) :
    LocallyIntegrable (fun x => u (coords x)) (volume : Measure Space) := by
  intro x
  obtain ⟨s,hs,k⟩ := l (coords x)
  exact ⟨coords ⁻¹' s,coords.continuous.continuousAt hs,
    (coords_measure.integrableOn_comp_preimage
      coords.toHomeomorph.measurableEmbedding).mpr k⟩

theorem weak_cover (c : Clifford γ) (sZ : ContDiff ℝ ∞ Z)
    (skew : ∀ x u v, ⟪Z x u,v⟫_ℂ = -⟪u,Z x v⟫_ℂ)
    (l : LocallyIntegrable u volume) (W : SmallWeak γ Z u) :
    WeakSolution frame (symbol γ) (fun x => -Z (coords x)) (fun x => u (coords x)) := by
  refine weak_local (pull_integrable l) (sZ.comp coords.contDiff).neg
    (fun y => coords ⁻¹' Metric.ball (coords y) (1/4))
    (fun y => Metric.isOpen_ball.preimage coords.continuous)
    (fun y => Metric.mem_ball_self (by norm_num)) ?_
  intro y ψ sψ cψ tψ
  let φ : Point → ℂ := fun x => (starRingEnd ℂ) (ψ (coords.symm x))
  have sφ : ContDiff ℝ ∞ φ := Complex.conjCLE.contDiff.comp (sψ.comp coords.symm.contDiff)
  have dφ (x : Point) (i : Fin 4) : (starRingEnd ℂ) (fderiv ℝ φ x (Pi.single i 1)) =
      fderiv ℝ ψ (coords.symm x) (frame i) := by
    have a : HasFDerivAt φ ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        ((fderiv ℝ ψ (coords.symm x)).comp (coords.symm : Point →L[ℝ] Space))) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
        (((sψ.differentiable (by simp)) (coords.symm x)).hasFDerivAt.comp x
          coords.symm.hasFDerivAt)
    rw [a.fderiv,← coords_frame]
    simp
  have ts : tsupport φ ⊆ Metric.ball (coords y) (1/4) := by
    have a : tsupport φ ⊆ coords.symm ⁻¹' tsupport ψ := by
      refine closure_minimal ?_ ((isClosed_tsupport ψ).preimage coords.symm.continuous)
      intro x hx
      refine subset_tsupport ψ fun z => hx ?_
      have q : ψ (coords.symm x) = 0 := z
      simp only [φ,q,map_zero]
    intro x hx
    have b := tψ (a hx)
    simpa using b
  let P : Point → V := fun x => (∑ i, fderiv ℝ ψ (coords.symm x) (frame i) •
    symbol γ (frame i) (u x)) + ψ (coords.symm x) • (-Z x) (u x)
  have pair (w : V) (x : Point) :
      ⟪u x,(∑ i, fderiv ℝ φ x (Pi.single i 1) • γ i w) + φ x • Z x w⟫_ℂ = ⟪P x,w⟫_ℂ := by
    simp only [P,inner_add_left,inner_add_right,sum_inner,inner_sum,inner_smul_left,
      inner_smul_right,symbol_frame,c.hermitian,ContinuousLinearMap.neg_apply,inner_neg_left,
      skew,neg_neg,← dφ,Complex.conj_conj]
    rfl
  have z : ∫ x, P x = 0 := by
    by_cases i : Integrable P
    · refine ext_inner_right ℂ fun w : V => ?_
      rw [inner_zero_left]
      have a := W φ w (coords y) sφ ts
      simp only [pair] at a
      have b := integral_inner (𝕜:=ℂ) i w
      have d : ∫ x, ⟪P x,w⟫_ℂ = (starRingEnd ℂ) (∫ x, ⟪w,P x⟫_ℂ) := by
        rw [← integral_conj]
        simp only [inner_conj_symm]
      rw [← inner_conj_symm (𝕜:=ℂ),← b,← d,a]
    · exact integral_undef i
  rw [← z,← coords_measure.integral_comp coords.toHomeomorph.measurableEmbedding]
  simp only [P,ContinuousLinearEquiv.symm_apply_apply]

/-- A locally integrable field solving the equation on small tests is almost
everywhere equal to a smooth strong solution. -/
theorem clifford_regularity (c : Clifford γ) (sZ : ContDiff ℝ ∞ Z)
    (skew : ∀ x u v, ⟪Z x u,v⟫_ℂ = -⟪u,Z x v⟫_ℂ)
    (l : LocallyIntegrable u volume) (W : SmallWeak γ Z u) :
    ∃ f : Point → V, ContDiff ℝ ∞ f ∧
      (∀ x, (∑ i, γ i (fderiv ℝ f x (Pi.single i 1))) + Z x (f x) = 0) ∧ u =ᵐ[volume] f := by
  have sM : ContDiff ℝ ∞ (fun x : Space => -Z (coords x)) := (sZ.comp coords.contDiff).neg
  have w := weak_cover c sZ skew l W
  obtain ⟨g,sg,eg⟩ := weak_regularity one_pos (fun p v => by rw [one_mul,symbol_norm c])
    (pull_integrable l) sM w
  have wg : WeakSolution frame (symbol γ) (fun x => -Z (coords x)) g := by
    intro ψ a b
    rw [← w ψ a b]
    refine integral_congr_ae ?_
    filter_upwards [eg] with x hx
    rw [hx]
  have st := strong_of_weak sg sM wg
  refine ⟨fun x => g (coords.symm x),sg.comp coords.symm.contDiff,fun x => ?_,?_⟩
  · have a := st (coords.symm x)
    have d (i : Fin 4) : fderiv ℝ (fun x => g (coords.symm x)) x (Pi.single i 1) =
        fderiv ℝ g (coords.symm x) (frame i) := by
      have b : HasFDerivAt (fun x => g (coords.symm x)) ((fderiv ℝ g (coords.symm x)).comp
          (coords.symm : Point →L[ℝ] Space)) x :=
        ((sg.differentiable (by simp)) (coords.symm x)).hasFDerivAt.comp x coords.symm.hasFDerivAt
      rw [b.fderiv,← coords_frame]
      simp
    simp only [symbol_frame,← d,ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.neg_apply] at a
    rw [a]
    exact neg_add_cancel _
  · filter_upwards [coords_back.quasiMeasurePreserving.ae eg] with x hx
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx

end XuGap.MagneticKernel
end
#print axioms XuGap.MagneticKernel.weak_cover
#print axioms XuGap.MagneticKernel.clifford_regularity
