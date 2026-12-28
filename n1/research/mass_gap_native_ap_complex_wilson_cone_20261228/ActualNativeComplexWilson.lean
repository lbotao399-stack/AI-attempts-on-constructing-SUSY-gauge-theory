import XuGap.ActualNativeComplexAlias
import XuGap.ActualNativeStripSeparation
namespace XuGap.ActualNativeComplexWilson
noncomputable section
open Set Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAlias XuGap.ActualNativeStripSeparation
open XuGap.NativeOverlapGradientSymbol947

def complexW (q : Fin 4→ℂ) : ℂ :=
  (∑ i:Fin 4, (1-Complex.cos (q i)))-1
def complexQ (q : Fin 4→ℂ) : ℂ :=
  complexW q ^2 + ∑ i:Fin 4, Complex.sin (q i)^2
def uniformC : ℝ := (1+4*(1+Real.exp 1))^2+4*(Real.exp 1)^2
def uniformWidth : ℝ := 1/(32*uniformC)

theorem complexQ_real (q:Fin 4→ℝ) :
    complexQ (fun i=>(q i:ℂ))=(((wilsonW q)^2+wilsonS2 q:ℝ):ℂ) := by
  simp [complexQ,complexW,wilsonW,wilsonT,wilsonZ,wilsonS2,Complex.ofReal_sum]

theorem complexQ_real_ge_one (q:Fin 4→ℝ) :
    1≤(complexQ (fun i=>(q i:ℂ))).re := by
  rw [complexQ_real,Complex.ofReal_re]
  have h:=wilsonOmega_ge_one q
  have he:(wilsonOmega q)^2=(wilsonW q)^2+wilsonS2 q:=by
    unfold wilsonOmega
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _))
  nlinarith

/-- The actual literal Wilson radicand is uniformly bounded on unit
complex product strip, for all real momenta. -/
theorem complexQ_strip_bound (q:Fin 4→ℂ) (hq:∀ i,|(q i).im|<1) :
    ‖complexQ q‖≤uniformC := by
  have hc (i:Fin 4) : ‖Complex.cos (q i)‖≤Real.exp 1 :=
    (cos_strip_upper _).trans (Real.exp_le_exp.mpr (hq i).le)
  have hs (i:Fin 4) : ‖Complex.sin (q i)‖≤Real.exp 1 :=
    (sin_strip_upper _).trans (Real.exp_le_exp.mpr (hq i).le)
  have hW : ‖complexW q‖≤1+4*(1+Real.exp 1) := by
    unfold complexW
    calc
      _≤‖∑ i:Fin 4,(1-Complex.cos (q i))‖+‖(1:ℂ)‖:=norm_sub_le _ _
      _≤(∑ i:Fin 4,‖(1:ℂ)-Complex.cos (q i)‖)+1 :=by rw [norm_one]; exact add_le_add_right (norm_sum_le _ _) _
      _≤(∑ _i:Fin 4, (1+Real.exp 1))+1 :=by
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro i hi
        exact (norm_sub_le _ _).trans (by simpa using add_le_add_left (hc i) ‖(1:ℂ)‖)
      _=_:=by simp; ring
  unfold complexQ uniformC
  calc
    _≤‖complexW q ^2‖+‖∑ i:Fin 4,Complex.sin (q i)^2‖:=norm_add_le _ _
    _ ≤ (1+4*(1+Real.exp 1))^2+∑ i:Fin 4,(Real.exp 1)^2 := by
      apply add_le_add
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hW 2
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hs i) 2
    _=_:=by simp

theorem complexQ_slice_differentiable (q:Fin 4→ℂ) (i:Fin 4) :
    Differentiable ℂ (fun w=>complexQ (Function.update q i w)) := by
  have h (j:Fin 4) : Differentiable ℂ (fun w:ℂ=>Function.update q i w j) := by
    by_cases hj:j=i
    · subst j; simp [Function.update_self, differentiable_id]
    · simp only [Function.update_of_ne hj]; exact (differentiable_const (q j):Differentiable ℂ (fun _:ℂ=>q j))
  have hcos (j:Fin 4) : Differentiable ℂ (fun w:ℂ=>1-Complex.cos (Function.update q i w j)):=
    (differentiable_const 1).sub (Complex.differentiable_cos.comp (h j))
  have hsin (j:Fin 4) : Differentiable ℂ (fun w:ℂ=>Complex.sin (Function.update q i w j)^2):=
    (Complex.differentiable_sin.comp (h j)).pow 2
  have hsum1 (s:Finset (Fin 4)) : Differentiable ℂ (fun w:ℂ=>∑ j∈s,(1-Complex.cos (Function.update q i w j))):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert j s hj ih=>simpa [Finset.sum_insert hj] using (hcos j).add ih
  have hsum2 (s:Finset (Fin 4)) : Differentiable ℂ (fun w:ℂ=>∑ j∈s,Complex.sin (Function.update q i w j)^2):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert j s hj ih=>simpa [Finset.sum_insert hj] using (hsin j).add ih
  unfold complexQ complexW
  exact (((hsum1 Finset.univ).sub (differentiable_const 1)).pow 2).add (hsum2 Finset.univ)

theorem uniformC_positive : 0 < uniformC := by
  unfold uniformC
  positivity

theorem uniformWidth_positive : 0 < uniformWidth := by
  unfold uniformWidth
  exact div_pos zero_lt_one (mul_pos (by norm_num) uniformC_positive)

theorem uniformWidth_le_half : uniformWidth≤(1:ℝ)/2 := by
  unfold uniformWidth
  apply (div_le_iff₀ (mul_pos (by norm_num) uniformC_positive)).mpr
  unfold uniformC
  have hE : 0<Real.exp 1 :=Real.exp_pos _
  nlinarith

/-- Positive real radicand on an explicit common four-dimensional
strip. This establishes the actual branch rather than selecting a
different sign independently on each alias. -/
theorem complexQ_re_floor (q:Fin 4→ℂ) (hq:∀ i,|(q i).im|≤uniformWidth) :
    (1:ℝ)/2≤(complexQ q).re := by
  have hv:=polystrip_variation complexQ 1 uniformC uniformWidth (by norm_num)
    uniformC_positive.le uniformWidth_positive.le uniformWidth_le_half
    (fun p i _ w _=>(complexQ_slice_differentiable p i).differentiableAt)
    complexQ_strip_bound q hq
  have he : (4:ℝ)*(uniformC/(1/4))*uniformWidth=1/2 := by
    unfold uniformWidth
    field_simp [uniformC_positive.ne']
    ring
  have hv' : ‖complexQ q-complexQ (fun i=>((q i).re:ℂ))‖≤1/2 :=by
    change ‖complexQ q-complexQ (fun i=>((q i).re:ℂ))‖ ≤ (4:ℝ)*(uniformC/(1/4))*uniformWidth at hv
    rwa [he] at hv
  have hr := complexQ_real_ge_one (fun i=>(q i).re)
  have hd := Complex.abs_re_le_norm (complexQ q-complexQ (fun i=>((q i).re:ℂ)))
  rw [Complex.sub_re] at hd
  linarith [(abs_le.mp (hd.trans hv')).1]

def complexOmega (q:Fin 4→ℂ) : ℂ := Complex.exp (Complex.log (complexQ q)/2)

theorem complexOmega_square (q:Fin 4→ℂ) (hq:∀ i,|(q i).im|≤uniformWidth) :
    (complexOmega q)^2=complexQ q := by
  have hn : complexQ q≠0 := by
    intro h
    have hh:=complexQ_re_floor q hq
    rw [h,Complex.zero_re] at hh
    norm_num at hh
  unfold complexOmega
  rw [pow_two,←Complex.exp_add,show Complex.log (complexQ q)/2+Complex.log (complexQ q)/2=Complex.log (complexQ q) by ring,Complex.exp_log hn]

theorem complexOmega_slice_differentiable (q:Fin 4→ℂ) (i:Fin 4) (w:ℂ)
    (hq:∀ j,|((Function.update q i w) j).im|≤uniformWidth) :
    DifferentiableAt ℂ (fun v=>complexOmega (Function.update q i v)) w := by
  have hQ:=complexQ_slice_differentiable q i
  have h0 : complexQ (Function.update q i w) ∈ Complex.slitPlane:=
    Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by norm_num) (complexQ_re_floor _ hq)))
  unfold complexOmega
  exact Complex.differentiable_exp.differentiableAt.comp w
    (((Complex.differentiableAt_log h0).comp w hQ.differentiableAt).div_const 2)


theorem complexOmega_real (q : Fin 4→ℝ) :
    complexOmega (fun i=>(q i:ℂ))=(wilsonOmega q:ℂ) := by
  have hn : 0<(wilsonW q)^2+wilsonS2 q:=by
    have h:=complexQ_real_ge_one q
    rw [complexQ_real,Complex.ofReal_re] at h
    exact lt_of_lt_of_le zero_lt_one h
  unfold complexOmega wilsonOmega
  rw [complexQ_real,←Complex.ofReal_log hn.le,←Complex.ofReal_ofNat,←Complex.ofReal_div,←Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn]
  congr 1
  ring

#print axioms XuGap.ActualNativeComplexWilson.complexOmega_real
#print axioms XuGap.ActualNativeComplexWilson.complexQ_real
#print axioms XuGap.ActualNativeComplexWilson.complexQ_real_ge_one
#print axioms XuGap.ActualNativeComplexWilson.complexQ_strip_bound
#print axioms XuGap.ActualNativeComplexWilson.complexQ_slice_differentiable
#print axioms XuGap.ActualNativeComplexWilson.uniformC_positive
#print axioms XuGap.ActualNativeComplexWilson.uniformWidth_positive
#print axioms XuGap.ActualNativeComplexWilson.uniformWidth_le_half
#print axioms XuGap.ActualNativeComplexWilson.complexQ_re_floor
#print axioms XuGap.ActualNativeComplexWilson.complexOmega_square
#print axioms XuGap.ActualNativeComplexWilson.complexOmega_slice_differentiable
end
end XuGap.ActualNativeComplexWilson
