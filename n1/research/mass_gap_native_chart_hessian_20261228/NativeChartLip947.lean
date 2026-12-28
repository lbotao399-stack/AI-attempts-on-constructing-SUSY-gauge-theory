import XuGap.NativeChartProduct947
namespace XuGap.NativeChartLip947
noncomputable section
open Real Set
open scoped BigOperators
open XuGap.NativeGridCells947 XuGap.NativeChartPartition947 XuGap.NativeChartProduct947

theorem chartAxisCutoff_deriv_periodic (b:Bool) : Function.Periodic (deriv (chartAxisCutoff b)) 1 := by
  intro t
  rw [←deriv_comp_add_const]
  congr 1
  funext z
  exact chartAxisCutoff_periodic b z

theorem chartAxisCutoff_deriv_bounded (b:Bool) : ∃ C:ℝ,0≤C ∧ ∀ t,‖deriv (chartAxisCutoff b) t‖≤C := by
  have hc := (chartAxisCutoff_contDiff b 1).continuous_deriv (by norm_num)
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t
  have h : t-(⌊t⌋:ℝ)∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one t]⟩
  have hh := hC _ h
  have hp:deriv (chartAxisCutoff b) (t-(⌊t⌋:ℝ))=deriv (chartAxisCutoff b) t:=by
    simpa using (chartAxisCutoff_deriv_periodic b).sub_int_mul_eq (x:=t) ⌊t⌋
  rw [hp] at hh
  exact hh.trans (le_max_left _ _)

theorem chartAxisCutoff_global_lipschitz : ∃ C:ℝ,0≤C ∧ ∀ b x y, |chartAxisCutoff b x-chartAxisCutoff b y|≤C* |x-y|:=by
  obtain ⟨C0,h0,hC0⟩:=chartAxisCutoff_deriv_bounded false
  obtain ⟨C1,h1,hC1⟩:=chartAxisCutoff_deriv_bounded true
  let C:=max C0 C1
  have hC : 0≤C:=h0.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro b x y
  have hb (t:ℝ):‖deriv (chartAxisCutoff b) t‖≤C:=by
    cases b
    · exact (hC0 t).trans (le_max_left _ _)
    · exact (hC1 t).trans (le_max_right _ _)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ)
    (fun z _=> (chartAxisCutoff_contDiff b 1).differentiable (by norm_num) z)
    (fun z _=>hb z) (convex_univ) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hh

theorem chartAxisCutoff_abs_le_one (b:Bool) (x:ℝ) : |chartAxisCutoff b x|≤1:=by
  have h:=chartAxisCutoff_sq_sum x
  rw [Fintype.sum_bool] at h
  cases b <;> nlinarith [sq_nonneg (chartAxisCutoff false x),sq_nonneg (chartAxisCutoff true x),
    sq_abs (chartAxisCutoff false x),sq_abs (chartAxisCutoff true x),abs_nonneg (chartAxisCutoff false x),abs_nonneg (chartAxisCutoff true x)]

theorem abs_product_diff_le {I:Type*} (s:Finset I) (f g:I→ℝ)
    (hf:∀ i∈s,|f i|≤1) (hg:∀ i∈s,|g i|≤1) :
    |(∏ i∈s,f i)-(∏ i∈s,g i)|≤∑ i∈s,|f i-g i|:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    have hf' := hf i (Finset.mem_insert_self _ _)
    have hg' := hg i (Finset.mem_insert_self _ _)
    have hsf : ∀ j∈s,|f j|≤1:=fun j hj=>hf j (Finset.mem_insert_of_mem hj)
    have hsg : ∀ j∈s,|g j|≤1:=fun j hj=>hg j (Finset.mem_insert_of_mem hj)
    have hP : |∏ j∈s,f j|≤1:=by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun j _=>abs_nonneg _) hsf
    rw [show f i*(∏ j∈s,f j)-g i*(∏ j∈s,g j) =
      (f i-g i)*(∏ j∈s,f j)+g i*((∏ j∈s,f j)-(∏ j∈s,g j)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    calc
      _≤|f i-g i| *1+1* |(∏ j∈s,f j)-(∏ j∈s,g j)|:=by gcongr
      _≤_:=by simpa using add_le_add_left (ih hsf hsg) |f i-g i|

/-- Uniform product Lipschitz constant on the actual R4 cover:
after a lattice coordinate wraps, use the exact integer-periodic
lift before applying this bound. -/
theorem chartCutoff_global_lipschitz : ∃ L:ℝ,0≤L ∧ ∀ c x y,|chartCutoff c x-chartCutoff c y|≤L*‖x-y‖:=by
  obtain ⟨C,hC,hLip⟩:=chartAxisCutoff_global_lipschitz
  refine ⟨4*C,by positivity,?_⟩
  intro c x y
  unfold chartCutoff
  calc
    _≤∑ i:Fin 4,|chartAxisCutoff (c i) (x i)-chartAxisCutoff (c i) (y i)|:=
      abs_product_diff_le _ _ _ (fun i _=>chartAxisCutoff_abs_le_one _ _) (fun i _=>chartAxisCutoff_abs_le_one _ _)
    _≤∑ i:Fin 4,C*‖x-y‖:=by
      apply Finset.sum_le_sum
      intro i hi
      apply (hLip (c i) (x i) (y i)).trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact (norm_le_pi_norm (x-y) i)
    _=_:=by simp; ring

end
end XuGap.NativeChartLip947
#print axioms XuGap.NativeChartLip947.chartAxisCutoff_deriv_periodic
#print axioms XuGap.NativeChartLip947.chartAxisCutoff_deriv_bounded
#print axioms XuGap.NativeChartLip947.chartAxisCutoff_global_lipschitz
#print axioms XuGap.NativeChartLip947.chartAxisCutoff_abs_le_one
#print axioms XuGap.NativeChartLip947.abs_product_diff_le
#print axioms XuGap.NativeChartLip947.chartCutoff_global_lipschitz
