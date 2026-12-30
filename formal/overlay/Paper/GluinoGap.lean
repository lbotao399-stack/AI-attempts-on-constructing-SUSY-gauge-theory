import Paper.Cells

/-! # The gap of the gluino form

The overlap operator is small only on fields that are almost covariantly constant. The cell average is not small on them. -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
section
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- The square of the norm of a vector. -/
def sq (x : n → ℂ) : ℝ := ∑ p, ‖x p‖^2
/-- The real part of the quadratic form. -/
def form' (A : Matrix n n ℂ) (x : n → ℂ) : ℝ := (star x ⬝ᵥ A *ᵥ x).re
lemma sq_nonneg' (x : n → ℂ) : 0 ≤ sq x := Finset.sum_nonneg fun _ _ => by positivity
lemma sq_eq (x : n → ℂ) : sq x=(star x ⬝ᵥ x).re := by
  simp only [sq,dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp [Complex.mul_re]
lemma form_add (A B : Matrix n n ℂ) (x) : form' (A+B) x=form' A x+form' B x := by simp [form',add_mulVec,dotProduct_add]
lemma form_sub (A B : Matrix n n ℂ) (x) : form' (A-B) x=form' A x-form' B x := by simp [form',sub_mulVec,dotProduct_sub]
lemma form_smul (c : ℝ) (A : Matrix n n ℂ) (x) : form' (c • A) x=c*form' A x := by simp [form',smul_mulVec,dotProduct_smul]
lemma form_one (x : n → ℂ) : form' 1 x=sq x := by rw [form',one_mulVec,sq_eq]
lemma form_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) (x) : form' (∑ i ∈ s, A i) x=∑ i ∈ s, form' (A i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form']
  | insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,form_add,ih]
lemma form_mul (A B : Matrix n n ℂ) (x) : form' (star A*B) x=(star (A *ᵥ x) ⬝ᵥ (B *ᵥ x)).re := by
  rw [form',← mulVec_mulVec,dotProduct_mulVec,star_mulVec]; rfl
lemma form_square (A : Matrix n n ℂ) (x) : form' (star A*A) x=sq (A *ᵥ x) := by rw [form_mul,sq_eq]
lemma form_star (A : Matrix n n ℂ) (x) : form' (star A) x=form' A x := by
  have h := form_mul A 1 x
  rw [mul_one,one_mulVec] at h
  rw [h,form',← Complex.conj_re,← Complex.star_def,star_dotProduct,star_star]
lemma form_mono {A B : Matrix n n ℂ} (h : A ≤ B) (x) : form' A x ≤ form' B x := by
  have := (Matrix.le_iff.mp h).re_dotProduct_nonneg x
  have e : 0 ≤ form' (B-A) x := this
  rw [form_sub] at e; linarith
lemma sq_bound (A : Matrix n n ℂ) (x) : sq (A *ᵥ x) ≤ ‖A‖^2*sq x := by
  have := l2_opNorm_mulVec A (WithLp.toLp 2 x)
  have := pow_le_pow_left₀ (norm_nonneg _) this 2
  rwa [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at this
lemma cross_bound' (u v : n → ℂ) : (star u ⬝ᵥ v).re ≤ √(sq u)*√(sq v) := by
  calc _ ≤ ‖star u ⬝ᵥ v‖ := Complex.re_le_norm _
    _ ≤ ∑ p, ‖u p‖*‖v p‖ := (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => by simp))
    _ ≤ _ := by
      refine Real.le_sqrt_of_sq_le ?_ |>.trans (le_of_eq (Real.sqrt_mul (sq_nonneg' u) _))
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
end

section
open YM.CF
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (W : WilsonFrame n) (s : Safe W.H)
include s
lemma absolute_bound {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (g : c • (1 : Op n) ≤ W.H^2) : c • (1 : Op n) ≤ polarity W.H*W.H := by
  obtain ⟨U,d,h⟩ := spectral_exists W.H s.self
  have s' := s; rw [h] at s'
  rw [h,polarity_spectral U d s',spectral_mul,← spectral_one U,spectral_smul,spectral_le]
  rw [h,spectral_pow,← spectral_one U,spectral_smul,spectral_le] at g
  intro i
  have gi := g i
  simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Pi.pow_apply,Pi.mul_apply] at gi ⊢
  unfold signRoles
  split_ifs with p
  · rw [one_mul]; nlinarith
  · rw [neg_one_mul]; nlinarith [not_lt.mp p]
lemma overlap_real : W.overlap+star W.overlap=(2:ℝ) • (star W.overlap*W.overlap) := by
  have a := W.chirSA.star_eq; have b := s.polar_star.star_eq
  have c := W.chirSq; have d := s.polar_square
  unfold WilsonFrame.overlap
  simp only [star_smul,star_trivial,star_add,star_one,star_mul,a,b,smul_mul_smul_comm,add_mul,mul_add,one_mul,mul_one]
  have : polarity W.H*W.chir*(W.chir*polarity W.H)=1 := by rw [mul_assoc,← mul_assoc W.chir,c,one_mul,d]
  rw [this]; module
/-- The covariant differences are bounded by the overlap operator. -/
lemma difference_bound {e : ℝ} (e0 : 0 ≤ e) (e1 : 30*e ≤ 1) (hw : ∀ i j, i<j → Switch (W.T i) (W.T j) e) (x : n → ℂ) :
    ∑ i, sq ((1-W.T i) *ᵥ x) ≤ 60*e*sq x+52*(√(sq (W.overlap *ᵥ x))*√(sq x)) := by
  have g := form_mono (absolute_bound W s (by linarith) (by linarith) (W.gap hw)) x
  have p : polarity W.H*W.H=(2:ℝ) • (star W.overlap*W.H0)-W.H0 := by
    have a := W.chirSA.star_eq; have b := s.polar_star.star_eq
    unfold WilsonFrame.overlap
    simp only [star_smul,star_trivial,star_add,star_one,star_mul,a,b,smul_mul_assoc,add_mul,one_mul,smul_smul]
    rw [WilsonFrame.H,← mul_assoc]; module
  have q : form' W.H0 x=-sq x+(1/2)*∑ i, sq ((1-W.T i) *ᵥ x) := by
    have z : ∀ i, form' (W.gamma i*W.diff i) x=0 := fun i => by
      have h := form_star (W.gamma i*W.diff i) x
      rw [star_mul,W.diff_skew,(W.gammaSA i).star_eq,neg_mul,← (W.spin_diff i i).eq] at h
      have k : form' (-(W.gamma i*W.diff i)) x=-form' (W.gamma i*W.diff i) x := by simp [form',neg_mulVec]
      rw [k] at h; linarith
    have k : form' (-1 : Matrix n n ℂ) x=-sq x := by rw [← form_one]; simp [form',neg_mulVec]
    unfold WilsonFrame.H0 WilsonFrame.inc
    rw [form_add,k,form_sum,Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [form_add,z,add_zero,W.lap_factor,form_smul,form_square]
  rw [p,form_smul,form_one,form_sub,form_smul,form_mul,q] at g
  have c := cross_bound' (W.overlap *ᵥ x) (W.H0 *ᵥ x)
  have n0 : ‖W.H0‖ ≤ 13 := by
    have h : W.H0=W.chir*W.H := by rw [WilsonFrame.H,← mul_assoc,W.chirSq,one_mul]
    rw [h]; refine (norm_mul_le _ _).trans ?_
    rw [W.chir_norm,one_mul]; exact W.bounded
  have m : √(sq (W.H0 *ᵥ x)) ≤ 13*√(sq x) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (sq_nonneg' x)]
    refine (sq_bound _ _).trans ?_
    gcongr; exact sq_nonneg' x
  have t := mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg (sq (W.overlap *ᵥ x)))
  nlinarith
end
section
variable {N : ℕ+}
/-- The link of the gluino: the adjoint matrix, with a minus sign where the antiperiodic boundary condition is placed. -/
def gluinoLink (cut : Lattice N) (U : GaugeField N) (e : Lattice N × Fin 4) : unitaryGroup (Fin 3) ℂ :=
  (if e.1 e.2=cut e.2 then -1 else 1)*⟨adjoint (U e),adjoint_unitary (U e)⟩
open Classical in
/-- The average of the gluino over the cells of side `b`. The value at a base point is the sum of the transported values at the sites of
its cell, divided by their number. The value at every other site is zero. -/
def gluinoAverage (b : ℕ) (cut : Lattice N) (U : GaugeField N) : FieldOp N := of fun p q =>
  if (∀ i, offset b p.1 i=0) ∧ p.2.1=q.2.1 then
    ((b:ℂ)^4)⁻¹*∑ d : Fin 4 → Fin b, if p.1+cellPoint d=q.1 then (frame b (gluinoLink cut U) q.1).val p.2.2 q.2.2 else 0 else 0

/-- Unitary matrices as isometries. -/
def rotation : unitaryGroup (Fin 3) ℂ →* (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 3)) where
  toFun g := LinearIsometryEquiv.mk
    ({ toFun := fun v => WithLp.toLp 2 (g.val *ᵥ v.ofLp)
       invFun := fun v => WithLp.toLp 2 (star g.val *ᵥ v.ofLp)
       map_add' := fun v w => by ext; simp [mulVec_add]
       map_smul' := fun c v => by ext; simp [mulVec_smul]
       left_inv := fun v => by ext; simp [mulVec_mulVec]
       right_inv := fun v => by ext; simp [mulVec_mulVec] })
    fun v => by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      change sq (g.val *ᵥ v.ofLp)=sq v.ofLp
      rw [← form_square,show star g.val*g.val=1 from (mem_unitaryGroup_iff'.mp g.property),form_one]
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp [mulVec_mulVec]
lemma rotation_apply (g : unitaryGroup (Fin 3) ℂ) (v) (a) : rotation g v a=(g.val *ᵥ v.ofLp) a := rfl

variable (cut : Lattice N) (U : GaugeField N) (x : Component N → ℂ)
/-- One spin component. -/
def spinPart (s : Fin 4) (y : Lattice N) : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun a => x (y,s,a)
lemma sq_split : sq x=∑ s, size (fun y => ‖spinPart x s y‖)^2 := by
  simp only [size_sq,EuclideanSpace.norm_sq_eq,sq]
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]; rw [Finset.sum_comm]; rfl
lemma hopping_apply (i : Fin 4) (s y) : spinPart (hopping cut U i *ᵥ x) s y=rotation (gluinoLink cut U (y,i)) (spinPart x s (y+unitStep i)) := by
  ext a
  rw [rotation_apply]
  change ∑ q : Component N, hopping cut U i (y,s,a) q*x q=∑ c, (gluinoLink cut U (y,i)).val a c*x (y+unitStep i,s,c)
  have e : ∀ q : Component N, hopping cut U i (y,s,a) q*x q=if q.1=y+unitStep i then if q.2.1=s then (gluinoLink cut U (y,i)).val a q.2.2*x (y+unitStep i,s,q.2.2) else 0 else 0 := by
    rintro ⟨z,t,c⟩
    simp only [hopping,of_apply]
    by_cases h : y+unitStep i=z
    · subst h
      by_cases k : s=t
      · subst k
        simp only [if_true,Matrix.one_apply_eq,one_mul,gluinoLink]
        split_ifs
        · rw [neg_one_mul,neg_one_mul (⟨adjoint (U (y,i)),adjoint_unitary (U (y,i))⟩ : unitaryGroup (Fin 3) ℂ)]; rfl
        · simp
      · simp [Matrix.one_apply_ne k,Ne.symm k]
    · simp [h,Ne.symm h]
  simp only [e,Fintype.sum_prod_type]
  simp
lemma average_apply (b : ℕ) (s y) : spinPart (gluinoAverage b cut U *ᵥ x) s y=cellMean b (fun e => rotation (gluinoLink cut U e)) (spinPart x s) y := by
  classical
  ext a
  unfold cellMean
  change ∑ q : Component N, gluinoAverage b cut U (y,s,a) q*x q=_
  by_cases h : ∀ i, offset b y i=0
  · rw [if_pos h]
    have e : ∀ q : Component N, gluinoAverage b cut U (y,s,a) q*x q=∑ d : Fin 4 → Fin b, if q.1=y+cellPoint d then if q.2.1=s then
        ((b:ℂ)^4)⁻¹*((frame b (gluinoLink cut U) (y+cellPoint d)).val a q.2.2*x (y+cellPoint d,s,q.2.2)) else 0 else 0 := by
      rintro ⟨z,t,c⟩
      simp only [gluinoAverage,of_apply]
      by_cases k : s=t
      · subst k
        rw [if_pos ⟨h,rfl⟩,Finset.mul_sum,Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases l : y+cellPoint d=z
        · subst l; simp [mul_assoc]
        · simp [l,Ne.symm l]
      · rw [if_neg fun j => k j.2]; simp [Ne.symm k]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type]
    simp only [frame_map]
    simp [rotation_apply,mulVec,dotProduct,Finset.mul_sum,spinPart]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [gluinoAverage,h]
/-- The Poincaré inequality for the gluino. -/
lemma gluino_poincare {b : ℕ} (hb : 0<b) : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ (cut : Lattice N) (U : GaugeField N) (x : Component N → ℂ),
    sq x ≤ C*(∑ i, sq (hopping cut U i *ᵥ x-x)+sq (gluinoAverage b cut U *ᵥ x)) := by
  obtain ⟨C,C0,H⟩ := poincare (V:=EuclideanSpace ℂ (Fin 3)) hb
  refine ⟨8*C^2+1,by positivity,fun N hN cut U x => ?_⟩
  set W := fun e => rotation (gluinoLink cut U e)
  have a : ∀ s, size (fun y => ‖spinPart x s y‖)^2 ≤ 2*C^2*(size (slopes W (spinPart x s))^2+size (fun y => ‖spinPart (gluinoAverage b cut U *ᵥ x) s y‖)^2) := fun s => by
    have h := H N hN W (spinPart x s)
    simp only [average_apply]
    have := pow_le_pow_left₀ (size_nonneg _) h 2
    refine this.trans ?_
    nlinarith [sq_nonneg (C*(size (slopes W (spinPart x s))-size fun y => ‖cellMean b W (spinPart x s) y‖))]
  have c : ∀ s, size (slopes W (spinPart x s))^2 ≤ 4*∑ i, size (fun y => ‖spinPart (hopping cut U i *ᵥ x-x) s y‖)^2 := fun s => by
    simp only [size_sq]
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have k := sq_sum_le_card_mul_sum_sq (s:=(Finset.univ : Finset (Fin 4))) (f:=fun i => ‖W (y,i) (spinPart x s (y+unitStep i))-spinPart x s y‖)
    simp only [Finset.card_univ,Fintype.card_fin] at k
    refine k.trans (le_of_eq ?_)
    push_cast; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hopping_apply]; rfl
  have t : ∑ i, sq (hopping cut U i *ᵥ x-x)=∑ s, ∑ i, size (fun y => ‖spinPart (hopping cut U i *ᵥ x-x) s y‖)^2 := by
    simp only [sq_split]; rw [Finset.sum_comm]
  rw [t,sq_split x,sq_split (gluinoAverage b cut U *ᵥ x)]
  calc _ ≤ ∑ s, 2*C^2*(4*∑ i, size (fun y => ‖spinPart (hopping cut U i *ᵥ x-x) s y‖)^2+size (fun y => ‖spinPart (gluinoAverage b cut U *ᵥ x) s y‖)^2) :=
        Finset.sum_le_sum fun s _ => (a s).trans (by gcongr; exact c s)
    _ = 8*C^2*∑ s, ∑ i, size (fun y => ‖spinPart (hopping cut U i *ᵥ x-x) s y‖)^2+2*C^2*∑ s, size (fun y => ‖spinPart (gluinoAverage b cut U *ᵥ x) s y‖)^2 := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]; ring
    _ ≤ _ := by
        have p1 : 0 ≤ ∑ s, ∑ i, size (fun y => ‖spinPart (hopping cut U i *ᵥ x-x) s y‖)^2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        have p2 : 0 ≤ ∑ s, size (fun y => ‖spinPart (gluinoAverage b cut U *ᵥ x) s y‖)^2 := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith [mul_nonneg (sq_nonneg C) p2]

/-- The form of the gluino fluctuations: the overlap operator and the square of the average. -/
def gluinoForm (b : ℕ) (cut : Lattice N) (U : GaugeField N) : FieldOp N := overlap cut U+star (gluinoAverage b cut U)*gluinoAverage b cut U
/-- **The gap of the gluino form.** -/
theorem gluino_gap {b : ℕ} (hb : 0<b) : ∃ ε c : ℝ, 0<ε ∧ 0<c ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ (cut : Lattice N) (U : GaugeField N),
    (∀ x i j, i ≠ j → ‖adjoint (plaquette U x i j)-1‖ ≤ ε) → Regular U ∧ HasGap c (gluinoForm b cut U) := by
  obtain ⟨C,C0,H⟩ := gluino_poincare hb
  set ε := min (1/60) (1/(240*C)) with hε
  have ε0 : 0<ε := by positivity
  have ε1 : ε ≤ 1/60 := min_le_left _ _
  have ε2 : 60*ε*C ≤ 1/4 := by
    have : ε ≤ 1/(240*C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨ε,(4*(C+(52*C)^2))⁻¹,ε0,by positivity,fun N hN cut U h => ?_⟩
  have r : Regular U := fun x i j k => (h x i j k).trans ε1
  refine ⟨r,fun x => ?_⟩
  change _*sq x ≤ form' _ x
  letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra
  have s := YM.CF.Lat.band adjointHom U cut (plaq_regular U r)
  have w : YM.CF.Lat.PlaqBound adjointHom U ε := by
    intro x i j hij
    have := h x i j hij
    convert this using 3
    change adjoint _=adjoint _
    congr 1
    simp only [YM.Lattice.square,YM.Lattice.travel,YM.Lattice.Step.pos_read,YM.Lattice.Step.vec_pos,
      YM.Lattice.Step.neg_read,YM.Lattice.Step.vec_neg,mul_one]
    rw [show x+YM.Lattice.step i+YM.Lattice.step j-YM.Lattice.step i=x+YM.Lattice.step j by abel,
      show x+YM.Lattice.step i+YM.Lattice.step j+-YM.Lattice.step i-YM.Lattice.step j=x by abel]
    simp only [plaquette,_root_.mul_inv_rev,mul_assoc]; rfl
  have d := difference_bound (YM.CF.Lat.frame adjointHom U cut) s ε0.le (by linarith) (fun i j hij => YM.CF.Lat.shiftNear adjointHom U cut i j hij.ne ε0.le w) x
  have o := overlap_real (YM.CF.Lat.frame adjointHom U cut) s
  rw [overlap_is cut U r] at d o
  have t : ∑ i, sq ((1-(YM.CF.Lat.frame adjointHom U cut).T i) *ᵥ x)=∑ i, sq (hopping cut U i *ᵥ x-x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change sq ((1-YM.CF.Lat.shift adjointHom U cut i) *ᵥ x)=_
    rw [shift_is,sub_mulVec,one_mulVec]
    simp only [sq,Pi.sub_apply]; exact Finset.sum_congr rfl fun p _ => by rw [norm_sub_rev]
  rw [t] at d
  have e : form' (overlap cut U) x=sq (overlap cut U *ᵥ x) := by
    have := congrArg (fun A => form' A x) o
    simp only [form_add,form_smul,form_star,form_square] at this; linarith
  unfold gluinoForm
  rw [form_add,e,form_square]
  have p := H N hN cut U x
  set X := sq x
  set D := sq (overlap cut U *ᵥ x)
  set Q := sq (gluinoAverage b cut U *ᵥ x)
  have X0 : 0 ≤ X := sq_nonneg' _
  have D0 : 0 ≤ D := sq_nonneg' _
  have Q0 : 0 ≤ Q := sq_nonneg' _
  -- `52 C √D √X ≤ X/4 + (52 C)² D`
  have y : 52*C*(√D*√X) ≤ X/4+(52*C)^2*D := by
    have := sq_nonneg (√X/2-52*C*√D)
    nlinarith [Real.sq_sqrt X0,Real.sq_sqrt D0]
  have z : X ≤ 4*(C+(52*C)^2)*(D+Q) := by
    have a1 : X ≤ C*(60*ε*X+52*(√D*√X)+Q) := p.trans (by gcongr)
    have a2 : 60*ε*C*X ≤ 1/4*X := mul_le_mul_of_nonneg_right ε2 X0
    have a3 : 0 ≤ C*D := by positivity
    have a4 : 0 ≤ (52*C)^2*Q := by positivity
    nlinarith
  rw [inv_mul_le_iff₀ (by positivity)]; exact z
end

end
end Paper
