import Paper.GluinoForm
import Paper.Chiral

/-! # The quadratic form of the gauge field

The second derivative of the Wilson action along `t ↦ exp (i t A) U`, for every gauge field `U`. -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
/-- The hermitian matrix with the coordinates `v`. -/
def pauliSum (v : Fin 3 → ℝ) : Two := ∑ a, (v a : ℂ) • pauli a
/-- Hermitian matrices with trace zero. -/
def Generator (Y : Two) : Prop := star Y=Y ∧ trace Y=0
lemma generator_pauli (v : Fin 3 → ℝ) : Generator (pauliSum v) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSum,pauli,Fin.sum_univ_three,Matrix.add_apply]
  · simp [pauliSum,pauli,Fin.sum_univ_three,trace_fin_two]
/-- The element `exp (i v·σ)` of the gauge group. -/
def expSU (v : Fin 3 → ℝ) : SU2 := ⟨NormedSpace.exp (I • pauliSum v),by
  have h := generator_pauli v
  refine mem_specialUnitaryGroup_iff.mpr ⟨?_,by rw [exp_diagonalize _ h.1,h.2]; simp⟩
  letI : NormedAlgebra ℚ Two := NormedAlgebra.restrictScalars ℚ ℂ _
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff,star_smul,h.1]; simp⟩
/-- A field of infinitesimal changes of the links: three real numbers for each link. -/
abbrev LinkField (N : ℕ+) := Lattice N × Fin 4 × Fin 3 → ℝ
/-- The matrix that belongs to a link. -/
def linkMatrix (A : LinkField N) (e : Lattice N × Fin 4) : Two := pauliSum fun a => A (e.1,e.2,a)
/-- The gauge field `exp (i t A) U`. -/
def bend (A : LinkField N) (t : ℝ) (U : GaugeField N) : GaugeField N := fun e => expSU (fun a => t*A (e.1,e.2,a))*U e
/-- The Wilson action: the sum of `1 - tr U_p / 2` over the plaquettes. -/
def wilsonAction (U : GaugeField N) : ℝ := ∑ x, ∑ i, ∑ j, if i<j then 1-(trace (plaquette U x i j).val).re/2 else 0
/-- Conjugation. -/
def turn (g : SU2) (Y : Two) : Two := g.val*Y*star g.val

lemma su_left (g : SU2) : star g.val*g.val=1 := mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp g.property).1
lemma su_right (g : SU2) : g.val*star g.val=1 := mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp g.property).1
lemma su_norm (g : SU2) : ‖g.val‖=1 := CStarRing.norm_of_mem_unitary ⟨su_left g,su_right g⟩
lemma turn_mul (g h : SU2) (Y) : turn (g*h) Y=turn g (turn h Y) := by
  change (g.val*h.val)*Y*star (g.val*h.val)=_; rw [star_mul]; simp only [turn,mul_assoc]
lemma turn_one (Y) : turn 1 Y=Y := by simp [turn]
lemma turn_add (g) (X Y) : turn g (X+Y)=turn g X+turn g Y := by simp [turn,mul_add,add_mul]
lemma turn_sub (g) (X Y) : turn g (X-Y)=turn g X-turn g Y := by simp [turn,mul_sub,sub_mul]
lemma turn_norm (g : SU2) (Y : Two) : ‖turn g Y‖=‖Y‖ := by
  have a : ∀ (g : SU2) (Y : Two), ‖turn g Y‖ ≤ ‖Y‖ := fun g Y => by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star,su_norm,mul_one]; refine (norm_mul_le _ _).trans ?_
    rw [su_norm,one_mul]
  refine le_antisymm (a g Y) ?_
  have := a g⁻¹ (turn g Y); rwa [← turn_mul,inv_mul_cancel,turn_one] at this
lemma Generator.turn {Y : Two} (h : Generator Y) (g : SU2) : Generator (turn g Y) := by
  constructor
  · simp only [Paper.turn,star_mul,star_star,h.1,mul_assoc]
  · rw [Paper.turn,trace_mul_comm,← mul_assoc,su_left,one_mul,h.2]
lemma Generator.add {X Y : Two} (h : Generator X) (k : Generator Y) : Generator (X+Y) := ⟨by rw [star_add,h.1,k.1],by rw [trace_add,h.2,k.2,add_zero]⟩
lemma Generator.neg {X : Two} (h : Generator X) : Generator (-X) := ⟨by rw [star_neg,h.1],by rw [trace_neg,h.2,neg_zero]⟩
lemma Generator.sub {X Y : Two} (h : Generator X) (k : Generator Y) : Generator (X-Y) := by rw [sub_eq_add_neg]; exact h.add k.neg
lemma Generator.smul {X : Two} (h : Generator X) (c : ℝ) : Generator (c • X) := ⟨by rw [star_smul,h.1]; simp,by rw [trace_smul,h.2,smul_zero]⟩
lemma generator_zero : Generator 0 := ⟨star_zero _,trace_zero _ _⟩
lemma generator_sum {ι : Type*} (s : Finset ι) (f : ι → Two) (h : ∀ i, Generator (f i)) : Generator (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact generator_zero
  | insert i s k ih => rw [Finset.sum_insert k]; exact (h i).add ih
/-- The square of the norm of a generator. -/
lemma Generator.norm_sq {Y : Two} (h : Generator Y) : ‖Y‖^2=(trace (Y*Y)).re/2 := by
  have e : Y 1 1=-Y 0 0 := by have := h.2; rw [trace_fin_two] at this; linear_combination this
  have a := congrFun (congrFun h.1 0) 0
  have b := congrFun (congrFun h.1 1) 0
  rw [star_apply] at a b
  have q : Y*Y=((Complex.normSq (Y 0 0)+Complex.normSq (Y 0 1) : ℝ) : ℂ) • (1 : Two) := by
    have n0 : ((Complex.normSq (Y 0 0) : ℝ) : ℂ)=Y 0 0*Y 0 0 := by rw [← Complex.mul_conj,← Complex.star_def,a]
    have n1 : ((Complex.normSq (Y 0 1) : ℝ) : ℂ)=Y 0 1*Y 1 0 := by rw [← Complex.mul_conj,← Complex.star_def,b]
    ext i j
    have p : ((Complex.normSq (Y 0 0)+Complex.normSq (Y 0 1) : ℝ) : ℂ)=Y 0 0*Y 0 0+Y 0 1*Y 1 0 := by rw [Complex.ofReal_add,n0,n1]
    rw [p,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul]
    fin_cases i <;> fin_cases j
    · change Y 0 0*Y 0 0+Y 0 1*Y 1 0=_*(1:Two) 0 0; rw [Matrix.one_apply_eq,mul_one]
    · change Y 0 0*Y 0 1+Y 0 1*Y 1 1=_*(1:Two) 0 1; rw [Matrix.one_apply_ne (by decide),e]; ring
    · change Y 1 0*Y 0 0+Y 1 1*Y 1 0=_*(1:Two) 1 0; rw [Matrix.one_apply_ne (by decide),e]; ring
    · change Y 1 0*Y 0 1+Y 1 1*Y 1 1=_*(1:Two) 1 1; rw [Matrix.one_apply_eq,e]; ring
  have n : 0 ≤ Complex.normSq (Y 0 0)+Complex.normSq (Y 0 1) := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have l : ‖Y‖^2=‖Y*Y‖ := by
    have := CStarRing.norm_star_mul_self (x:=Y)
    rw [h.1] at this; rw [_root_.sq,this]
  rw [l,q,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_of_nonneg n,trace_smul,trace_one]
  simp
lemma trace_two (A : Two) : |(trace A).re| ≤ 2*‖A‖ := by
  refine (Complex.abs_re_le_norm _).trans ((trace_bound A).trans (by simp))

/-! ## The second derivative of one plaquette -/
/-- The second derivative of `-tr (e^{iY₁} e^{iY₂} e^{iY₃} e^{iY₄} P) / 2`. -/
def bending (Y₁ Y₂ Y₃ Y₄ P : Two) : ℝ :=
  (trace ((Y₁*Y₁+Y₂*Y₂+Y₃*Y₃+Y₄*Y₄+2 • (Y₁*Y₂+Y₁*Y₃+Y₁*Y₄+Y₂*Y₃+Y₂*Y₄+Y₃*Y₄))*P)).re/2
/-- Up to an error proportional to the distance of `P` from one, this is the square of the norm of the sum. -/
lemma bending_bound {Y₁ Y₂ Y₃ Y₄ P : Two} (h₁ : Generator Y₁) (h₂ : Generator Y₂) (h₃ : Generator Y₃) (h₄ : Generator Y₄) :
    ‖Y₁+Y₂+Y₃+Y₄‖^2-‖P-1‖*(‖Y₁‖+‖Y₂‖+‖Y₃‖+‖Y₄‖)^2 ≤ bending Y₁ Y₂ Y₃ Y₄ P := by
  set Q := Y₁*Y₁+Y₂*Y₂+Y₃*Y₃+Y₄*Y₄+2 • (Y₁*Y₂+Y₁*Y₃+Y₁*Y₄+Y₂*Y₃+Y₂*Y₄+Y₃*Y₄) with hQ
  have a : trace Q=trace ((Y₁+Y₂+Y₃+Y₄)*(Y₁+Y₂+Y₃+Y₄)) := by
    rw [hQ]; simp only [add_mul,mul_add,trace_add,two_nsmul]
    rw [trace_mul_comm Y₂ Y₁,trace_mul_comm Y₃ Y₁,trace_mul_comm Y₄ Y₁,trace_mul_comm Y₃ Y₂,trace_mul_comm Y₄ Y₂,trace_mul_comm Y₄ Y₃]
    ring
  have n : ‖Q‖ ≤ (‖Y₁‖+‖Y₂‖+‖Y₃‖+‖Y₄‖)^2 := by
    have m : ∀ X Y : Two, ‖X*Y‖ ≤ ‖X‖*‖Y‖ := norm_mul_le
    have t : ‖Q‖ ≤ ‖Y₁*Y₁‖+‖Y₂*Y₂‖+‖Y₃*Y₃‖+‖Y₄*Y₄‖+2*(‖Y₁*Y₂‖+‖Y₁*Y₃‖+‖Y₁*Y₄‖+‖Y₂*Y₃‖+‖Y₂*Y₄‖+‖Y₃*Y₄‖) := by
      rw [hQ,two_nsmul]
      refine (norm_add_le _ _).trans ?_
      have s4 : ‖Y₁*Y₁+Y₂*Y₂+Y₃*Y₃+Y₄*Y₄‖ ≤ ‖Y₁*Y₁‖+‖Y₂*Y₂‖+‖Y₃*Y₃‖+‖Y₄*Y₄‖ := norm_add₄_le
      have s6 : ‖Y₁*Y₂+Y₁*Y₃+Y₁*Y₄+Y₂*Y₃+Y₂*Y₄+Y₃*Y₄‖ ≤ ‖Y₁*Y₂‖+‖Y₁*Y₃‖+‖Y₁*Y₄‖+‖Y₂*Y₃‖+‖Y₂*Y₄‖+‖Y₃*Y₄‖ :=
        (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left norm_add₄_le _)) _)
      have := norm_add_le (Y₁*Y₂+Y₁*Y₃+Y₁*Y₄+Y₂*Y₃+Y₂*Y₄+Y₃*Y₄) (Y₁*Y₂+Y₁*Y₃+Y₁*Y₄+Y₂*Y₃+Y₂*Y₄+Y₃*Y₄)
      linarith
    linarith [m Y₁ Y₁,m Y₂ Y₂,m Y₃ Y₃,m Y₄ Y₄,m Y₁ Y₂,m Y₁ Y₃,m Y₁ Y₄,m Y₂ Y₃,m Y₂ Y₄,m Y₃ Y₄]
  have e : bending Y₁ Y₂ Y₃ Y₄ P=(trace Q).re/2+(trace (Q*(P-1))).re/2 := by
    unfold bending; rw [← hQ,mul_sub,mul_one,trace_sub,Complex.sub_re]; ring
  rw [e,a,← ((h₁.add h₂).add h₃ |>.add h₄).norm_sq]
  have u := trace_two (Q*(P-1))
  have v : ‖Q*(P-1)‖ ≤ (‖Y₁‖+‖Y₂‖+‖Y₃‖+‖Y₄‖)^2*‖P-1‖ := (norm_mul_le _ _).trans (by gcongr)
  have w := neg_abs_le (trace (Q*(P-1))).re
  nlinarith
/-- The path `exp (i t Y)`. -/
def flow (Y : Two) (t : ℝ) : Two := NormedSpace.exp (t • (I • Y))
lemma flow_zero (Y) : flow Y 0=1 := by simp [flow]
lemma flow_deriv (Y : Two) (t : ℝ) : HasDerivAt (flow Y) ((I • Y)*flow Y t) t := hasDerivAt_exp_smul_const' (I • Y) t
/-- `f` is differentiable and its derivative has the derivative `v` at zero. -/
def Second (f : ℝ → ℝ) (v : ℝ) : Prop := ∃ f' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) ∧ HasDerivAt f' v 0
lemma Second.deriv {f : ℝ → ℝ} {v : ℝ} (h : Second f v) : _root_.deriv (_root_.deriv f) 0=v := by
  obtain ⟨f',a,b⟩ := h
  rw [show _root_.deriv f=f' from funext fun t => (a t).deriv]; exact b.deriv
lemma Second.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {v : ι → ℝ} (h : ∀ i, Second (f i) (v i)) : Second (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, v i) := by
  choose f' a b using h
  exact ⟨fun t => ∑ i ∈ s, f' i t,fun t => HasDerivAt.fun_sum fun i _ => a i t,HasDerivAt.fun_sum fun i _ => b i⟩
lemma second_zero : Second (fun _ => 0) 0 := ⟨fun _ => 0,fun t => hasDerivAt_const t 0,hasDerivAt_const 0 0⟩
lemma bending_second (Y₁ Y₂ Y₃ Y₄ P : Two) :
    Second (fun t => 1-(trace (flow Y₁ t*flow Y₂ t*flow Y₃ t*flow Y₄ t*P)).re/2) (bending Y₁ Y₂ Y₃ Y₄ P) := by
  set T : Two →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A => -(trace (A*P)).re/2, map_add' := fun A B => by simp [add_mul,trace_add]; ring, map_smul' := fun c A => by simp [trace_smul]; ring } with hT
  have f : (fun t => 1-(trace (flow Y₁ t*flow Y₂ t*flow Y₃ t*flow Y₄ t*P)).re/2)=fun t => 1+T (flow Y₁ t*flow Y₂ t*flow Y₃ t*flow Y₄ t) := by
    funext t; change _=1+(-(trace (_*P)).re/2); ring
  have d1 : ∀ t, HasDerivAt (fun t => 1+T (flow Y₁ t*flow Y₂ t*flow Y₃ t*flow Y₄ t))
      (T ((((I • Y₁)*flow Y₁ t*flow Y₂ t+flow Y₁ t*((I • Y₂)*flow Y₂ t))*flow Y₃ t+flow Y₁ t*flow Y₂ t*((I • Y₃)*flow Y₃ t))*flow Y₄ t+flow Y₁ t*flow Y₂ t*flow Y₃ t*((I • Y₄)*flow Y₄ t))) t := fun t =>
    (T.hasFDerivAt.comp_hasDerivAt t ((((flow_deriv Y₁ t).mul (flow_deriv Y₂ t)).mul (flow_deriv Y₃ t)).mul (flow_deriv Y₄ t))).const_add 1
  rw [f]; refine ⟨_,d1,?_⟩
  have a1 := flow_deriv Y₁ 0; have a2 := flow_deriv Y₂ 0; have a3 := flow_deriv Y₃ 0; have a4 := flow_deriv Y₄ 0
  have d2 := T.hasFDerivAt.comp_hasDerivAt (0:ℝ) (((((((a1.const_mul (I • Y₁)).mul a2).add (a1.mul (a2.const_mul (I • Y₂)))).mul a3).add ((a1.mul a2).mul (a3.const_mul (I • Y₃)))).mul a4).add
    (((a1.mul a2).mul a3).mul (a4.const_mul (I • Y₄))))
  refine HasDerivAt.congr_deriv d2 ?_
  simp only [flow_zero,mul_one,one_mul,Pi.add_apply,Pi.mul_apply]
  change -(trace (_*P)).re/2=_
  unfold bending
  rw [neg_div,← neg_div,← Complex.neg_re,← trace_neg,← neg_mul]
  congr 4
  have k : ∀ X Z : Two, (I • X)*(I • Z)=-(X*Z) := fun X Z => by rw [smul_mul_smul_comm,I_mul_I,neg_one_smul]
  simp only [add_mul,mul_add,k,neg_add,neg_neg,two_nsmul]
  abel
end
end Paper
