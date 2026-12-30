import Paper.Slope

/-! # Integration by parts

For the Grassmann variables: the integral of a derivative vanishes. For the gauge field: the integral of the derivative
along a one-parameter subgroup acting on one link vanishes, because the measure is invariant. -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Module MeasureTheory Filter CliffordAlgebra
open scoped Topology
noncomputable section
section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Setting `θ_p = 0`. -/
def drop (p : n) : Matrix n n ℂ := diagonal fun q => if q=p then 0 else 1
lemma drop_gen (p q : n) : subst (drop p) (gen q : Grass n)=if q=p then 0 else gen q := by
  unfold drop; rw [subst_diagonal]; split_ifs <;> simp
lemma drop_spec (p : n) (x : Grass n) : subst (drop p) x=x-deriv p x*gen p := by
  induction x using CliffordAlgebra.right_induction (Q:=(0:QuadraticForm ℂ (n → ℂ))) with
  | algebraMap r =>
    have : deriv p (algebraMap ℂ (Grass n) r)=0 := by rw [Algebra.algebraMap_eq_smul_one,map_smul,deriv_one,smul_zero]
    change subst (drop p) (algebraMap ℂ (Grass n) r)=algebraMap ℂ (Grass n) r-deriv p (algebraMap ℂ (Grass n) r)*gen p
    rw [this,zero_mul,sub_zero,AlgHom.commutes]
  | add x y hx hy => 
    change subst (drop p) (x+y : Grass n)=(x+y : Grass n)-deriv p (x+y : Grass n)*gen p
    rw [map_add,map_add,hx,hy,add_mul]; abel
  | mul_ι v x hx =>
    change subst (drop p) (x*ExteriorAlgebra.ι ℂ v : Grass n)=(x*ExteriorAlgebra.ι ℂ v : Grass n)-deriv p (x*ExteriorAlgebra.ι ℂ v : Grass n)*gen p
    rw [vector_gen,Finset.mul_sum,map_sum,map_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_smul_comm,map_smul,map_smul,map_mul,hx,drop_gen,deriv_gen,smul_mul_assoc,← smul_sub]
    congr 1
    by_cases h : q=p
    · subst h; simp only [if_true]; rw [mul_zero,sub_mul,mul_assoc,gen_sq,mul_zero,sub_zero,sub_self]
    · rw [if_neg h,if_neg (Ne.symm h),zero_sub,neg_mul,sub_neg_eq_add,sub_mul,mul_assoc,mul_assoc,gen_swap p q,mul_neg,sub_neg_eq_add]
/-- The Berezin integral of a derivative vanishes. -/
theorem berezin_deriv (p : n) (x : Grass n) : berezinOn (deriv p x)=0 := by
  have k : subst (drop p) (deriv p x)=deriv p x := by
    have a := drop_spec p (deriv p x)
    have z : deriv p (deriv p x)=0 := contractRight_contractRight (Q:=(0:QuadraticForm ℂ (n → ℂ))) (LinearMap.proj p) x
    rwa [z,zero_mul,sub_zero] at a
  have d : det (drop p)=0 := by
    unfold drop; rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  have := berezin_subst (drop p) (deriv p x)
  rwa [k,d,zero_mul] at this

/-- Elements past which the derivative moves without a sign. -/
def Passes (p : n) (H : Grass n) : Prop := ∀ O : Grass n, deriv p (O*H)=O*deriv p H+deriv p O*H
lemma Passes.one (p : n) : Passes p (1 : Grass n) := fun O => by simp [deriv_one]
lemma Passes.add {p : n} {H K : Grass n} (h : Passes p H) (k : Passes p K) : Passes p (H+K) := fun O => by
  rw [mul_add,map_add,h,k,map_add]; noncomm_ring
lemma Passes.smul {p : n} {H : Grass n} (h : Passes p H) (c : ℂ) : Passes p (c • H) := fun O => by
  rw [mul_smul_comm,map_smul,h,map_smul,smul_add,mul_smul_comm,mul_smul_comm]
lemma Passes.sum {ι : Type*} (s : Finset ι) {p : n} {H : ι → Grass n} (h : ∀ i, Passes p (H i)) : Passes p (∑ i ∈ s, H i) := fun O => by
  rw [Finset.mul_sum,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i O
lemma Passes.mul {p : n} {H K : Grass n} (h : Passes p H) (k : Passes p K) : Passes p (H*K) := fun O => by
  rw [← mul_assoc,k,h,k]; noncomm_ring
lemma Passes.pow {p : n} {H : Grass n} (h : Passes p H) : ∀ k : ℕ, Passes p (H^k)
  | 0 => by simpa using Passes.one p
  | k+1 => by rw [pow_succ]; exact (h.pow k).mul h
lemma passes_pair (p q r : n) : Passes p (gen q*gen r : Grass n) := fun O => by
  rw [← mul_assoc,deriv_gen,deriv_gen,deriv_gen]
  have e : deriv p (gen q : Grass n)=if p=q then 1 else 0 := by
    have := deriv_gen p q (1 : Grass n); rwa [one_mul,deriv_one,zero_mul,sub_zero] at this
  rw [e]
  split_ifs <;> simp only [mul_zero,zero_mul,sub_zero,one_mul,zero_sub] <;> noncomm_ring
/-- The derivative of the quadratic form. -/
def slopeForm (M : Matrix n n ℂ) (p : n) : Grass n := (1/2:ℂ) • ∑ q, (M q p-M p q) • gen q
lemma deriv_form (M : Matrix n n ℂ) (p : n) : deriv p (form M)=slopeForm M p := by
  have e : ∀ q r : n, deriv p (gen q*gen r : Grass n)=(if p=r then gen q else 0)-(if p=q then gen r else 0) := fun q r => by
    have := deriv_gen p q (1 : Grass n); rw [one_mul,deriv_one,zero_mul,sub_zero] at this
    rw [deriv_gen,this]; split_ifs <;> simp
  unfold form slopeForm
  rw [map_smul,map_sum]; congr 1
  simp only [map_sum,map_smul,e,smul_sub,Finset.sum_sub_distrib,sub_smul,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  congr 1
  rw [Finset.sum_comm]; simp
lemma passes_form (M : Matrix n n ℂ) (p : n) : Passes p (form M) := by
  unfold form; exact (Passes.sum _ fun q => Passes.sum _ fun r => (passes_pair p q r).smul _).smul _
lemma passes_gaussian (M : Matrix n n ℂ) (p : n) : Passes p (gaussianOn M) := by
  unfold gaussianOn; exact Passes.sum _ fun k => ((passes_form M p).pow k).smul _
lemma deriv_power (M : Matrix n n ℂ) (p : n) : ∀ k : ℕ, deriv p (form M^(k+1))=((k+1:ℕ):ℂ) • (form M^k*slopeForm M p)
  | 0 => by simp [deriv_form]
  | k+1 => by
    have c := Subalgebra.mem_center_iff.mp (form_even M)
    rw [pow_succ,passes_form M p,deriv_power M p k,deriv_form,smul_mul_assoc,mul_assoc,c,← mul_assoc,← pow_succ]
    nth_rw 1 [← one_smul ℂ (form M^(k+1)*slopeForm M p)]
    rw [← add_smul]; congr 1; push_cast; ring
theorem deriv_gaussian (M : Matrix n n ℂ) (p : n) : deriv p (gaussianOn M)=gaussianOn M*slopeForm M p := by
  have z : form M^Fintype.card n*slopeForm M p=0 := by
    have a := deriv_power M p (Fintype.card n)
    rw [power_zero (form_body M),map_zero] at a
    exact (smul_eq_zero.mp a.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (Fintype.card n)))
  unfold gaussianOn
  have l : (∑ k ∈ Finset.range (Fintype.card n+1), (k.factorial:ℂ)⁻¹ • form M^k)*slopeForm M p=
      ∑ k ∈ Finset.range (Fintype.card n), ((k.factorial:ℂ)⁻¹ • form M^k)*slopeForm M p := by
    rw [Finset.sum_range_succ,add_mul,smul_mul_assoc _ (form M^Fintype.card n),z,smul_zero,add_zero,Finset.sum_mul]
  rw [l,Finset.sum_range_succ',map_add,map_sum]
  have o : deriv p ((Nat.factorial 0:ℂ)⁻¹ • form M^0)=0 := by simp [deriv_one]
  rw [o,add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,deriv_power,smul_smul,smul_mul_assoc]; congr 1
  rw [Nat.factorial_succ]; push_cast
  have : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [mul_inv,mul_comm ((k:ℂ)+1)⁻¹,mul_assoc,inv_mul_cancel₀ this,mul_one]
end

/-! ## The gauge field -/
section
lemma pauli_sq (a : Fin 3) : pauli a*pauli a=1 := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli,Matrix.mul_apply,Fin.sum_univ_two]
lemma pauli_adjoint (a : Fin 3) : star (pauli a)=pauli a := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]
/-- The one-parameter subgroup `exp (i t σ_a)`. -/
def arc (a : Fin 3) (t : ℝ) : SU2 := ⟨(Real.cos t:ℂ) • 1+(Complex.I*(Real.sin t:ℂ)) • pauli a,by
  have h : (Real.cos t:ℂ)^2+(Real.sin t:ℂ)^2=1 := by exact_mod_cast Real.cos_sq_add_sin_sq t
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,?_⟩
  · rw [star_add,StarModule.star_smul,StarModule.star_smul,star_one,pauli_adjoint,add_mul,mul_add,mul_add]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,pauli_sq,smul_smul,star_mul',Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
    have e : ((Real.cos t:ℂ)*(Real.cos t:ℂ)) • (1:Matrix (Fin 2) (Fin 2) ℂ)+((Real.sin t:ℂ)*(Real.sin t:ℂ)) • 1=1 := by
      rw [← add_smul,← sq,← sq,h,one_smul]
    refine Eq.trans ?_ e
    ext i j; simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linear_combination (-(Real.sin t:ℂ)^2*(1:Matrix (Fin 2) (Fin 2) ℂ) i j)*Complex.I_sq
  · fin_cases a <;> simp [pauli,det_fin_two,-Complex.ofReal_cos,-Complex.ofReal_sin] <;>
      first | linear_combination h-(Real.sin t:ℂ)^2*Complex.I_sq | linear_combination h+(Real.sin t:ℂ)^2*(Complex.I^2-1)*Complex.I_sq⟩
lemma arc_zero (a : Fin 3) : arc a 0=1 := Subtype.ext (by simp [arc])
lemma arc_add (a : Fin 3) (s t : ℝ) : arc a (s+t)=arc a s*arc a t := Subtype.ext (by
  change (arc a (s+t)).val=(arc a s).val*(arc a t).val
  simp only [arc,Real.cos_add,Real.sin_add]
  rw [add_mul,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,pauli_sq,smul_smul]
  ext i j; simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  linear_combination (-(Real.sin s:ℂ)*(Real.sin t:ℂ)*(1:Matrix (Fin 2) (Fin 2) ℂ) i j)*Complex.I_sq)
lemma arc_deriv (a : Fin 3) (i j) : HasDerivAt (fun t => (arc a t).val i j) (Complex.I*pauli a i j) 0 := by
  have c : HasDerivAt (fun t : ℝ => (Real.cos t:ℂ)) 0 0 := by simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have s : HasDerivAt (fun t : ℝ => (Real.sin t:ℂ)) 1 0 := by simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have := (c.mul_const ((1:Matrix (Fin 2) (Fin 2) ℂ) i j)).fun_add ((s.const_mul Complex.I).mul_const (pauli a i j))
  simpa [arc] using this

variable {N : ℕ+}
/-- The link `e` is multiplied by `exp (i t σ_a)` from the left. -/
def turnLink (e : Lattice N × Fin 4) (a : Fin 3) (t : ℝ) (U : GaugeField N) : GaugeField N := Function.update U e (arc a t*U e)
lemma turnLink_zero (e : Lattice N × Fin 4) (a) (U : GaugeField N) : turnLink e a 0 U=U := by
  unfold turnLink; rw [arc_zero,one_mul,Function.update_eq_self]
lemma turnLink_add (e : Lattice N × Fin 4) (a) (s t) (U : GaugeField N) : turnLink e a (s+t) U=turnLink e a s (turnLink e a t U) := by
  unfold turnLink; rw [Function.update_self,Function.update_idem,arc_add,mul_assoc]
lemma turnLink_preserves (e : Lattice N × Fin 4) (a t) : MeasurePreserving (turnLink e a t) (gaugeMeasure N) (gaugeMeasure N) := by
  have k : turnLink (N:=N) e a t=fun U i => (if i=e then arc a t else 1)*U i := by
    funext U i; unfold turnLink; by_cases h : i=e
    · subst h; simp
    · simp [h]
  rw [k]; unfold gaugeMeasure
  exact measurePreserving_pi (fun _ : Lattice N × Fin 4 => haar) (fun _ => haar) fun i => measurePreserving_mul_left haar _
lemma arc_continuous (a : Fin 3) : Continuous (arc a) := by unfold arc; refine Continuous.subtype_mk ?_ _; fun_prop
lemma turnLink_path (e : Lattice N × Fin 4) (a) (U : GaugeField N) : Continuous fun t => turnLink e a t U := by
  unfold turnLink; exact continuous_const.update e ((arc_continuous a).mul continuous_const)
/-- **Integration by parts.** The integral of a bounded derivative vanishes. -/
theorem integral_slope (e : Lattice N × Fin 4) (a : Fin 3) {f f' : GaugeField N → ℂ} (mf : Measurable f) (bf : ∃ C, ∀ U, ‖f U‖ ≤ C)
    (mg : Measurable f') (bg : ∃ C, ∀ U, ‖f' U‖ ≤ C) (d : ∀ U, HasDerivAt (fun t => f (turnLink e a t U)) (f' U) 0) :
    ∫ U, f' U ∂gaugeMeasure N=0 := by
  obtain ⟨C,hC⟩ := bf; obtain ⟨D,hD⟩ := bg
  have ms : ∀ t, Measurable (turnLink (N:=N) e a t) := fun t => (turnLink_preserves e a t).measurable
  have dt : ∀ (U : GaugeField N) (t : ℝ), HasDerivAt (fun t => f (turnLink e a t U)) (f' (turnLink e a t U)) t := fun U t => by
    have h := d (turnLink e a t U)
    have k : HasDerivAt (fun s => f (turnLink e a (s-t) (turnLink e a t U))) (f' (turnLink e a t U)) t := by
      have h' : HasDerivAt (fun s => f (turnLink e a s (turnLink e a t U))) (f' (turnLink e a t U)) (t-t) := by rwa [sub_self]
      exact h'.comp_sub_const t t
    simpa only [← turnLink_add,sub_add_cancel] using k
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=gaugeMeasure N) (F:=fun t U => f (turnLink e a t U)) (F':=fun t U => f' (turnLink e a t U))
    (x₀:=(0:ℝ)) (s:=Set.univ) (bound:=fun _ => D) Filter.univ_mem
    (Eventually.of_forall fun t => (mf.comp (ms t)).aestronglyMeasurable)
    ((integrable_const C).mono' (mf.comp (ms 0)).aestronglyMeasurable (Eventually.of_forall fun U => hC _))
    (mg.comp (ms 0)).aestronglyMeasurable (Eventually.of_forall fun U t _ => hD _) (integrable_const D)
    (Eventually.of_forall fun U t _ => dt U t)).2
  have c : (fun t => ∫ U, f (turnLink e a t U) ∂gaugeMeasure N)=fun _ => ∫ U, f U ∂gaugeMeasure N := by
    funext t
    have me : MeasurableEmbedding (turnLink (N:=N) e a t) := by
      have i : ∀ s U, turnLink (N:=N) e a (-s) (turnLink e a s U)=U := fun s U => by rw [← turnLink_add,neg_add_cancel,turnLink_zero]
      exact (MeasurableEquiv.mk ⟨turnLink e a t,turnLink e a (-t),i t,fun U => by have := i (-t) U; rwa [neg_neg] at this⟩ (ms t) (ms _)).measurableEmbedding
    exact (turnLink_preserves e a t).integral_comp me f
  rw [c] at key
  have := key.unique (hasDerivAt_const _ _)
  simpa only [turnLink_zero] using this
end
end
end Paper
