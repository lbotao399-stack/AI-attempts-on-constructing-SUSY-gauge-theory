import YM.CF.Toron.Average
import YM.CF.Reflect.Sides

/-!
# A Wilson line that winds the torus is not small on average

Let the weight `w` of a gauge field split under the site reflection in direction `i`:
`w` of a glued field squared is the product of `w` of the two mirror fields. Every weight
that is a product over plaquettes has this property. Then the average of `|tr P|²`, with
`P` the Wilson line around the torus in direction `i` in the fundamental representation,
is at least one. Since `|tr P|² ≤ 4`, a fixed share of the weight has `P` away from the
trace-zero class. This bound does not depend on the volume or on the coupling.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexConjugate
open SU Lat Lattice Cube Phase MeasureTheory Finset RP
attribute [local instance] opCStarAlgebra
variable {m B : Side} (i : Axis)

/-- The straight path of `k` steps in direction `i`. -/
abbrev run (i : Axis) (k : ℕ) : Walk := List.replicate k (posDir i)
/-- Half of the Wilson line, from the plane through the origin to the opposite plane. -/
def half (U : Skin m B) : E := travel U 0 (run i (CSide m B).val)
/-- The Wilson line around the torus in direction `i`. -/
def loop (U : Skin m B) : E := travel U 0 (run i (Domain m B).val)

private lemma run_stop (k : ℕ) (x : Site (Domain m B)) (j : Axis) :
    stop x (run i k) j=x j+(if j=i then (k:Per (Domain m B)) else 0) := by
  induction k generalizing x with
  | zero => simp [run,stop]
  | succ k h =>
    rw [run,List.replicate_succ,stop,h]
    simp only [Step.vec,posDir,Bool.false_eq_true,if_false,Pi.add_apply,step_apply]
    split_ifs <;> push_cast <;> ring

private lemma travel_mirror (U : Skin m B) (k : ℕ) (x y : Site (Domain m B))
    (h : ∀ j, y j=revX m B i x j-(if j=i then (k:Per (Domain m B)) else 0)) :
    travel (rayUK m B i U) x (run i k)=(travel U y (run i k))⁻¹ := by
  induction k generalizing x y with
  | zero => simp [run,travel]
  | succ k ih =>
    have hy : stop y (run i k)=revX m B i x-step i := by
      funext j; rw [run_stop,h,Pi.sub_apply,step_apply]; split_ifs <;> push_cast <;> ring
    have hs : travel U y (run i (k+1))=travel U y (run i k)*U (revX m B i x-step i,i) := by
      rw [show run i (k+1)=run i k++[posDir i] from List.replicate_succ' ..,travel_append,hy]
      simp only [travel,mul_one]; rfl
    rw [hs,run,List.replicate_succ,travel]
    rw [ih (x+(posDir i).vec) y (fun j ↦ by
      rw [show x+(posDir i).vec=x+step i from rfl,rev_steps,if_pos rfl,h,Pi.sub_apply,step_apply]
      split_ifs <;> push_cast <;> ring)]
    rw [mul_inv_rev]; congr 1
    change rayUK m B i U (x,i)=(U (revX m B i x-step i,i))⁻¹
    rw [reflect_E]; simp [rayE]

/-- The Wilson line is one half times the inverse of the mirror image of the other half. -/
lemma loop_split (U : Skin m B) : loop i U=half i U*(half i (rayUK m B i U))⁻¹ := by
  have hn : (Domain m B).val=(CSide m B).val+(CSide m B).val := by
    change (CSide m B).val*2=_; ring
  unfold loop half
  rw [show run i (Domain m B).val=run i (CSide m B).val++run i (CSide m B).val from
    (congrArg (run i) hn).trans (List.replicate_add ..),travel_append]
  rw [travel_mirror i U (CSide m B).val 0 (stop 0 (run i (CSide m B).val)) (fun j ↦ ?_),inv_inv]
  rw [run_stop,rev_rule]
  have hz : ((CSide m B).val:Per (Domain m B))+(CSide m B).val=0 := by
    have : (((Domain m B).val:ℕ):Per (Domain m B))=0 := ZMod.natCast_self _
    calc ((CSide m B).val:Per (Domain m B))+(CSide m B).val
        =(((CSide m B).val+(CSide m B).val:ℕ):Per (Domain m B)) := (Nat.cast_add _ _).symm
      _ =(((Domain m B).val:ℕ):Per (Domain m B)) := congrArg _ hn.symm
      _ =0 := this
  by_cases a : j=i
  · subst a; simpa using eq_neg_of_add_eq_zero_left hz
  simp [a,Ne.symm a]

private lemma run_visits (x : Site (Domain m B)) (k : ℕ) (y) (h : y∈visits x (run i k)) :
    ∃ l ≤ k, ∀ j, y j=x j+(if j=i then (l:Per (Domain m B)) else 0) := by
  induction k generalizing x with
  | zero => simp only [run,List.replicate_zero,visits,List.mem_singleton] at h; exact ⟨0,le_rfl,by simp [h]⟩
  | succ k ih =>
    rw [run,List.replicate_succ,visits,List.mem_cons] at h
    rcases h with h|h
    · exact ⟨0,Nat.zero_le _,by simp [h]⟩
    obtain ⟨l,hl,e⟩ := ih _ h
    refine ⟨l+1,by omega,fun j ↦ ?_⟩
    rw [e,show x+(posDir i).vec=x+step i from rfl,Pi.add_apply,step_apply]
    split_ifs <;> push_cast <;> ring

private lemma run_upper (y : Site (Domain m B)) (h : y∈visits 0 (run i (CSide m B).val)) :
    y∈upField m B i := by
  obtain ⟨l,hl,e⟩ := run_visits i 0 _ _ h
  refine (north_mem _ _).mpr ?_
  rw [e,if_pos rfl,Pi.zero_apply,zero_add]; unfold nextPlane
  rw [ZMod.val_natCast_of_lt (by have := suff_pos m B; change l<(CSide m B).val*2; omega)]
  exact hl

/-- The half line stays in the upper half of the torus. -/
lemma half_local {U V : Skin m B} (h : Agrees (upField m B i) U V) : half i U=half i V :=
  travel_local 0 _ U V fun e a b ↦ h e (run_upper i _ a) (run_upper i _ b)

/-- The Wilson line of a glued field. -/
lemma loop_glue (x y z : Pack m B) : loop i (tiedK m B i x y z).1=
    half i (tiedK m B i x y y).1*(half i (tiedK m B i x z z).1)⁻¹ := by
  rw [loop_split]; congr 1
  · exact half_local i (strum i x y z y).gaugeS
  congr 1
  rw [show rayUK m B i (tiedK m B i x y z).1=(tiedK m B i x z y).1 from congrArg Prod.fst (sew i x y z)]
  exact half_local i (strum i x z y z).gaugeS

/-! ## The average -/

/-- `w` of a glued field squared is the product of `w` of the two mirror fields. -/
def Splits (w : Pack m B → ℝ) : Prop :=
  ∀ x y z, w (tiedK m B i x y z)^2=w (tiedK m B i x y y)*w (tiedK m B i x z z)

/-- The entries of the half line of a mirror field. -/
def entries (x y : Pack m B) (a : F×F) : ℂ := fund (half i (tiedK m B i x y y).1) a.1 a.2

lemma entries_length (x y : Pack m B) : ∑ a, ‖entries i x y a‖^2=2 := by
  have h := congrArg Matrix.trace (Matrix.mem_unitaryGroup_iff.mp (fund_U (half i (tiedK m B i x y y).1)))
  rw [Matrix.trace_one] at h
  have : ((∑ a, ‖entries i x y a‖^2:ℝ):ℂ)=2 := by
    rw [Fintype.sum_prod_type]; push_cast
    simp_rw [← Complex.mul_conj']
    simpa [Matrix.trace,Matrix.mul_apply,Matrix.star_apply,entries,F] using h
  exact_mod_cast this

lemma trace_glue (x y z : Pack m B) : (fund (loop i (tiedK m B i x y z).1)).trace=
    overlap (entries i x y) (entries i x z) := by
  rw [loop_glue,fund_mul,fund_inv]
  simp [Matrix.trace,Matrix.mul_apply,Matrix.star_apply,overlap,entries,Fintype.sum_prod_type]

lemma half_cont : Continuous (half (m:=m) (B:=B) i) := Wilson.continuous_travel _ _
lemma loop_cont : Continuous (loop (m:=m) (B:=B) i) := Wilson.continuous_travel _ _

variable {i} {w : Pack m B → ℝ} {b : ℝ}

/-- The average of `|tr P|²` is at least one, for every weight that splits. -/
theorem loop_average (h0 : ∀ x, 0 ≤ w x) (hb : ∀ x, w x ≤ b) (hm : Measurable w) (hs : Splits i w) :
    ∫ x, w x ∂wheel m B ≤ ∫ x, w x*‖(fund (loop i x.1)).trace‖^2 ∂wheel m B := by
  let μ := wheel m B
  let k (x y : Pack m B) : ℝ := Real.sqrt (w (tiedK m B i x y y))
  have hT : Measurable fun p : Pack m B×Pack m B×Pack m B ↦ tiedK m B i p.1 p.2.1 p.2.2 := (spun m B i).measurable
  have hk (x) : Measurable (k x) :=
    (hm.comp (hT.comp (measurable_const.prodMk (measurable_id.prodMk measurable_id)))).sqrt
  have hw (x y z) : w (tiedK m B i x y z)=k x y*k x z := by
    unfold k; rw [← Real.sqrt_mul (h0 _),← hs,Real.sqrt_sq (h0 _)]
  have hbk (x y) : |k x y| ≤ Real.sqrt b := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hb _)
  have hS (x) : Sample μ (k x) (entries i x) 2 (Real.sqrt b) := by
    refine ⟨(hk x).aestronglyMeasurable,hbk x,fun a ↦ ?_,entries_length i x⟩
    have hc : Continuous fun y ↦ entries i x y a := by
      have := (fund_cont.comp (half_cont i)).comp (continuous_fst.comp
        ((tiedC i).comp (continuous_const.prodMk (continuous_id.prodMk continuous_id)) : Continuous fun y ↦ tiedK m B i x y y))
      exact (continuous_apply a.2).comp ((continuous_apply a.1).comp this)
    exact hc.measurable.aestronglyMeasurable
  have ht (x : Pack m B) : ‖(fund (loop i x.1)).trace‖^2 ≤ 4 := by
    have he (j : F) : ‖fund (loop i x.1) j j‖ ≤ 1 := entry_norm_bound_of_unitary (fund_U _) j j
    have : ‖(fund (loop i x.1)).trace‖ ≤ 2 := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ ↦ he j).trans ?_); simp [F]
    nlinarith [norm_nonneg (fund (loop i x.1)).trace]
  rcases isEmpty_or_nonempty (Pack m B) with hE|⟨⟨o⟩⟩
  · simp [integral_of_isEmpty]
  have hb0 : 0 ≤ b := (h0 o).trans (hb o)
  have hI1 : Integrable w μ := Integrable.of_bound hm.aestronglyMeasurable b
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (h0 x)]; exact hb x)
  have hL : Measurable fun x : Pack m B ↦ ‖(fund (loop i x.1)).trace‖^2 := by
    have : Continuous fun x : Pack m B ↦ (fund (loop i x.1)).trace :=
      (Continuous.matrix_trace continuous_id).comp ((fund_cont.comp (loop_cont i)).comp continuous_fst)
    exact (this.norm.pow 2).measurable
  have hwL : Measurable fun x ↦ w x*‖(fund (loop i x.1)).trace‖^2 := hm.mul hL
  have hI2 : Integrable (fun x ↦ w x*‖(fund (loop i x.1)).trace‖^2) μ :=
    Integrable.of_bound hwL.aestronglyMeasurable (b*4) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h0 x) (sq_nonneg _))]
      exact mul_le_mul (hb x) (ht x) (sq_nonneg _) hb0)
  have hq := spun m B i
  have hJ {f : Pack m B → ℝ} (h : Integrable f μ) :
      Integrable (fun x ↦ ∫ v, f (quill m B i (x,v)) ∂μ.prod μ) μ :=
    ((hq.integrable_comp h.aestronglyMeasurable).mpr h).integral_prod_left
  rw [heard m B i w hI1,heard m B i _ hI2]
  refine integral_mono (hJ hI1) (hJ hI2) fun x ↦ ?_
  have hC {f : Pack m B → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
      Integrable (fun v : Pack m B×Pack m B ↦ f (quill m B i (x,v))) (μ.prod μ) :=
    Integrable.of_bound (hf.comp (hT.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable c
      (Filter.Eventually.of_forall fun v ↦ hc _)
  have hA := hC hm (c:=b) fun x ↦ by rw [abs_of_nonneg (h0 x)]; exact hb x
  have hB := hC hwL (c:=b*4) fun x ↦ by
    rw [abs_of_nonneg (mul_nonneg (h0 x) (sq_nonneg _))]; exact mul_le_mul (hb x) (ht x) (sq_nonneg _) hb0
  dsimp only
  rw [integral_prod _ hA,integral_prod _ hB]
  have e1 : ∫ y, ∫ z, w (quill m B i (x,y,z)) ∂μ ∂μ=(∫ y, k x y ∂μ)^2 := by
    change ∫ y, ∫ z, w (tiedK m B i x y z) ∂μ ∂μ=_
    simp_rw [hw,integral_const_mul,integral_mul_const]; ring
  have e2 : ∫ y, ∫ z, w (quill m B i (x,y,z))*‖(fund (loop i (quill m B i (x,y,z)).1)).trace‖^2 ∂μ ∂μ=
      ∫ y, ∫ z, k x y*k x z*‖overlap (entries i x y) (entries i x z)‖^2 ∂μ ∂μ := by
    change ∫ y, ∫ z, w (tiedK m B i x y z)*‖(fund (loop i (tiedK m B i x y z).1)).trace‖^2 ∂μ ∂μ=_
    simp_rw [hw,trace_glue]
  rw [e1]; refine le_of_le_of_eq ?_ e2.symm
  have := (hS x).overlap_average
  rw [show (Fintype.card (F×F):ℝ)=4 by simp [F]] at this
  linarith
end YM.CF.Toron
end
